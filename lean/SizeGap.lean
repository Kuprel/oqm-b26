import GrowingTables
import FiveGap
import FiveFamily

/-!
# From one integer identity to the bound for all sizes

The parameter n is half the number of holes minus the first case. At a
maximum the two mixing polynomials are proportional, so every coefficient
gives an equation. The target ratio is a quotient U/V of polynomials in n. The certificate uses a nonnegative combination of these
equations whose coefficients are polynomials in n.
-/

namespace B26.Color.AllSizes
open Finset

/-- Weights for the difference of the two mixing coefficients. -/
def gapTerm (U V : Coef) (α : List Coef) (t : Tab) : Coef :=
  Coef.times (α.getD t.v.a [])
    (Coef.plus (Coef.smul (FourHoles.separate t) U) (Coef.smul (-FourHoles.merged t) V))

def gapCode (q : ℕ) (U V : Coef) (α : List Coef) : Packed :=
  sumWith (·+·) 0 (grid 5 5 q) fun t => Packed.scale (gapTerm U V α t) (Packed.term t.number 1)

def multipliers (α : List Coef) : Bool :=
  (α.all fun p => p.all fun z => decide (0 ≤ z)) && decide (0 < (α.getD 0 []).getD 0 0)

/-- Transpose symmetry if the flag is set, otherwise column exchange. -/
def relation (r : Tab × Bool × Coef) : Packed :=
  Packed.scale r.2.2 (Packed.term r.1.number 1 +
    if r.2.1 then Packed.term r.1.flip.number (-1) else Packed.term r.1.changeCols.number 1)

def relations (l : List (Tab × Bool × Coef)) : Packed := sumWith (·+·) 0 l relation

def moved (q : ℕ) (g : Tab → Tab) (l : Combination) : Packed :=
  sumWith (·+·) 0 l fun s => Packed.scale s.2 (sumWith (·+·) 0 (grid 5 5 q) (transferTerm g s.1 1))

def inGrid (f d : ℕ) (l : List Tab) : Bool :=
  l.all fun s => decide (s.rows = margins 5 f d ∧ s.cols = margins 5 f d)

def fixedTests (q : ℕ) (l : List Test) : Bool :=
  l.all fun a => a.valid && a.tabs.all fun u => decide (u.cols = margins 5 5 q ∧ u.rows = a.slots)

def growTests (f d : ℕ) (l : List Test) : Bool :=
  l.all fun a => a.valid && a.tabs.all fun u => growable f d u && decide (u.rows = a.slots)

noncomputable section
variable {P Q S : Poly Three} {w c : ℕ → ℝ} {n f d q r : ℕ} {F : ℝ} {l : Combination}
  {a : List Test} {g : Tab → Tab}

lemma inGrid_mem {l : List Tab} (h : inGrid f d l = true) {s : Tab} (hs : s ∈ l) :
    s ∈ grid 5 f d :=
  mem_tables.mpr (of_decide_eq_true (List.all_eq_true.mp h s hs))

def value (P : Poly Three) (m n : ℕ) (l : Combination) : ℝ :=
  sumWith (·+·) 0 l fun s => Coef.at' n s.2 * realCoeff P (s.1.growLast m)

lemma combination_rep {m : ℕ} (hw : Coordinates 5 f (d+m) P w) (hs : Packed.Steps n w)
    (hl : inGrid f d (l.map Prod.fst) = true) :
    Packed.Represents w l.encode (value P m n l) := by
  refine Packed.sumWith_rep fun s hm => ?_
  have hg := Tab.growLast_grid (inGrid_mem hl (List.mem_map_of_mem hm)) m
  have e := (Packed.term_rep w s.1.number 1).scale hs s.2
  rwa [← Tab.growLast_number m s.1, hw _ hg, Int.cast_one, one_mul] at e

lemma sum_positive {p : Test → Packed} (h : ∀ i ∈ a, PositiveCode w (p i)) :
    PositiveCode w (sumWith (·+·) 0 a p) := by
  induction a with
  | nil => exact ⟨0,le_rfl,Packed.zero_rep _⟩
  | cons i t ih =>
    exact (h i List.mem_cons_self).add (ih fun j hj => h j (List.mem_cons_of_mem i hj))

lemma agrees_nonneg {p q : Packed} {x : ℝ} (hp : PositiveCode w p)
    (hq : Packed.Represents w q x) (h : agrees p q = true) : 0 ≤ x := by
  obtain ⟨y,hy,e⟩ := hp
  simp only [agrees, Bool.and_eq_true, decide_eq_true_eq] at h
  exact hy.trans (le_of_eq (e.eq hq h.1 h.2))

lemma coordinates_steps (hf : f ≤ 7) (d : ℕ) (P : Poly Three) (t : ℝ) :
    ∃ w, Coordinates 5 f d P w ∧ Packed.Steps t w := by
  obtain ⟨u,hu⟩ := coordinates_exist 5 f d P
  obtain ⟨w,hs,hw⟩ := Packed.steps_exist t u
  exact ⟨w,fun t ht => (hw _ (Tab.number_small hf ht)).trans (hu t ht),hs⟩

theorem fixed_nonneg (hp : Positive P) (hb : bidegree 5 5 q P) (hr : Hermitian P)
    (ha : fixedTests q a = true) (hl : inGrid 5 q (l.map Prod.fst) = true)
    (h : agrees (sumWith (·+·) 0 a (Test.encode fixedPair)) l.encode = true) :
    0 ≤ value P 0 n l := by
  obtain ⟨w,hw,hs⟩ := coordinates_steps (f := 5) (by decide) q P n
  refine agrees_nonneg (sum_positive fun i hi => ?_) (combination_rep hw hs hl) h
  have hi := List.all_eq_true.mp ha i hi
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hi
  exact Test.positive (Test.rows hi.1 (Nat.cast_nonneg n) hs
    (gramPair_form hp i.slots _ fun j hj => (hi.2 _ (Test.tab_mem hj)).2)
    (fun u hu v hv => gramPair_symm hb hr (hi.2 u hu).1 (hi.2 v hv).1)
    fun u hu v hv => fixedPair_rep hw (hi.2 u hu).1 (hi.2 v hv).1)

lemma grow_rows {e : ℤ} (he : (d:ℤ) = 5+f+e) (hp : Positive P)
    (hb : bidegree 5 f (d+2*n) P) (hr : Hermitian P) (hw : Coordinates 5 f (d+2*n) P w)
    (hs : Packed.Steps n w) (ha : growTests f d a = true) {i : Test} (hi : i ∈ a) :
    ∃ r : ℕ → ℝ, 0 ≤ ∑ j ∈ range i.tabs.length, r j ∧
      ∀ j < i.tabs.length, Packed.Represents w (i.row (growPair e) j) (r j) := by
  have hi := List.all_eq_true.mp ha i hi
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hi
  refine Test.rows (V := fun u v => gramPair P (u.growTop (2*n)) (v.growTop (2*n)))
    hi.1 (Nat.cast_nonneg n) hs
    (gramPair_form hp ⟨i.slots.a+2*n,i.slots.b,i.slots.c⟩ _ fun j hj => ?_)
    (fun u hu v hv => gramPair_symm hb hr (growable_cols (hi.2 u hu).1)
      (growable_cols (hi.2 v hv).1))
    fun u hu v hv => growPair_rep he hw hs (hi.2 u hu).1 (hi.2 v hv).1
      ((hi.2 u hu).2.trans (hi.2 v hv).2.symm)
  have r := (hi.2 _ (Test.tab_mem hj)).2
  have r1 : (i.tab j).u.size = i.slots.a := congrArg Row.a r
  have r2 : (i.tab j).v.size = i.slots.b := congrArg Row.b r
  have r3 : (i.tab j).w.size = i.slots.c := congrArg Row.c r
  refine Row.ext ?_ r2 r3
  change (i.tab j).u.a+(i.tab j).u.b+((i.tab j).u.c+2*n) = i.slots.a+2*n
  rw [← r1, Row.size]
  omega

theorem grow_nonneg {e : ℤ} (hf : f ≤ 7) (he : (d:ℤ) = 5+f+e) (hp : Positive P)
    (hb : bidegree 5 f (d+2*n) P) (hr : Hermitian P) (ha : growTests f d a = true)
    (hl : inGrid f d (l.map Prod.fst) = true)
    (h : agrees (sumWith (·+·) 0 a (Test.encode (growPair e))) l.encode = true) :
    0 ≤ value P (2*n) n l := by
  obtain ⟨w,hw,hs⟩ := coordinates_steps hf (d+2*n) P n
  exact agrees_nonneg (sum_positive fun i hi =>
    Test.positive (grow_rows he hp hb hr hw hs ha hi)) (combination_rep hw hs hl) h

/-- A large test can be checked in groups of rows. -/
theorem parts_nonneg {e : ℤ} (hf : f ≤ 7) (he : (d:ℤ) = 5+f+e) (hp : Positive P)
    (hb : bidegree 5 f (d+2*n) P) (hr : Hermitian P) {i : Test}
    (ha : growTests f d [i] = true) {parts : List (List ℕ × Combination)}
    (hc : (parts.map Prod.fst).flatten = List.range i.tabs.length)
    (hq : ∀ p ∈ parts, inGrid f d (p.2.map Prod.fst) = true ∧
      agrees (sumWith (·+·) 0 p.1 (i.row (growPair e))) p.2.encode = true)
    (hl : inGrid f d (l.map Prod.fst) = true)
    (h : agrees (sumWith (·+·) 0 parts fun p => p.2.encode) l.encode = true) :
    0 ≤ value P (2*n) n l := by
  obtain ⟨w,hw,hs⟩ := coordinates_steps hf (d+2*n) P n
  obtain ⟨r,h0,rep⟩ := grow_rows he hp hb hr hw hs ha List.mem_cons_self
  refine agrees_nonneg ⟨_,h0,?_⟩ (combination_rep hw hs hl) h
  have split : ∑ j ∈ range i.tabs.length, r j =
      sumWith (·+·) 0 parts fun p => sumWith (·+·) 0 p.1 r := by
    rw [← sumWith_range, ← hc]
    simp only [sumWith_add, List.map_flatten, List.sum_flatten, List.map_map]
    rfl
  rw [split]
  refine Packed.sumWith_rep fun p hm => ?_
  obtain ⟨g,c⟩ := hq p hm
  simp only [agrees, Bool.and_eq_true, decide_eq_true_eq] at c
  have u : Packed.Represents w (sumWith (·+·) 0 p.1 (i.row (growPair e)))
      (sumWith (·+·) 0 p.1 r) := by
    refine Packed.sumWith_rep fun j hj => rep j (List.mem_range.mp ?_)
    rw [← hc]
    exact List.mem_flatten.mpr ⟨p.1,List.mem_map_of_mem hm,hj⟩
  have v := combination_rep hw hs g
  rwa [← u.eq v c.1 c.2] at v

lemma moved_rep (hw : Coordinates 5 5 q P w) (hs : Packed.Steps n w) {m : ℕ}
    (h : Transferred 5 q f (d+m) P Q g) (hl : inGrid f d (l.map Prod.fst) = true) :
    Packed.Represents w (moved q g l) (value Q m n l) := by
  refine Packed.sumWith_rep fun s hm => Packed.Represents.scale hs s.2 ?_
  have hg := Tab.growLast_grid (inGrid_mem hl (List.mem_map_of_mem hm)) m
  rw [h _ hg, mul_sum, List.sum_toFinset _ (show (grid 5 5 q).Nodup from tables_nodup ..),
    ← sumWith_add]
  refine Packed.sumWith_rep fun t ht => ?_
  have e := transferTerm_rep w g s.1 1 t
  rw [hw _ ht] at e
  convert e using 1
  simp only [Tab.growLast_corner, Tab.growLast_binom]
  push_cast
  ring

lemma relations_rep (h : Shape 5 q r P Q S) (hw : Coordinates 5 5 q P w)
    (hs : Packed.Steps n w) {l : List (Tab × Bool × Coef)}
    (hl : inGrid 5 q (l.map Prod.fst) = true) : Packed.Represents w (relations l) 0 := by
  have z : sumWith (·+·) 0 l (fun _ => (0:ℝ)) = 0 := by rw [sumWith_add]; simp
  rw [← z]
  refine Packed.sumWith_rep fun s hm => ?_
  have ht := inGrid_mem hl (List.mem_map_of_mem hm)
  rw [← mul_zero (Coef.at' n s.2.2)]
  refine Packed.Represents.scale hs s.2.2 ?_
  have a := Packed.term_rep w s.1.number 1
  split
  · have b := a.add (Packed.term_rep w s.1.flip.number (-1))
    rw [hw _ ht, hw _ (flip_grid ht), h.flip_coeff ht] at b
    simpa using b
  · have b := a.add (Packed.term_rep w s.1.changeCols.number 1)
    rw [hw _ ht, hw _ (changeCols_grid ht), h.cols_coeff (by decide) ht] at b
    simpa using b

lemma gap_rep (h : Shape 5 q r P Q S) (hw : Coordinates 5 5 q P w)
    (hs : Packed.Steps n w) (hc : Moments 5 P c) (hd : MergedMoments 5 P (fun k => F * c k))
    (U V : Coef) (α : List Coef) :
    Packed.Represents w (gapCode q U V α) (∑ k ∈ range 6, Coef.at' n (α.getD k []) * c k *
      (Coef.at' n U - Coef.at' n V * F)) := by
  have e : ∑ k ∈ range 6, Coef.at' n (α.getD k []) * c k * (Coef.at' n U - Coef.at' n V * F) =
      ∑ t ∈ (grid 5 5 q).toFinset, Coef.at' n (gapTerm U V α t) * realCoeff P t := by
    have s1 : ∀ k ∈ range 6, Coef.at' n (α.getD k []) * c k *
        (Coef.at' n U - Coef.at' n V * F) =
        ∑ t ∈ (grid 5 5 q).toFinset, if k = t.v.a then
          Coef.at' n (gapTerm U V α t) * realCoeff P t else 0 := by
      intro k hk
      have u := FourHoles.coeff_moment h probe FourHoles.separate
        FourHoles.separate_power hc.2.2 hk
      have v := FourHoles.coeff_moment h (fun z => mm (probe z) link) FourHoles.merged
        FourHoles.merged_power hd hk
      calc
        _ = Coef.at' n (α.getD k []) * (Coef.at' n U * c k - Coef.at' n V * (F * c k)) := by ring
        _ = _ := by
          rw [v, u, mul_sum, mul_sum, ← sum_sub_distrib, mul_sum]
          refine sum_congr rfl fun t _ => ?_
          split
          next hk =>
            subst hk
            rw [gapTerm, Coef.at_times, Coef.at_plus, Coef.at_smul, Coef.at_smul]
            push_cast
            ring
          next => ring
    rw [sum_congr rfl s1, sum_comm]
    refine sum_congr rfl fun t ht => ?_
    have hv := (Tab.mem_grid.mp (List.mem_toFinset.mp ht)).1.2.1
    rw [sum_ite_eq', if_pos (mem_range.mpr (by omega))]
  rw [e, List.sum_toFinset _ (show (grid 5 5 q).Nodup from tables_nodup ..), ← sumWith_add]
  refine Packed.sumWith_rep fun t ht => ?_
  have k := (Packed.term_rep w t.number 1).scale hs (gapTerm U V α t)
  rwa [hw _ ht, Int.cast_one, one_mul] at k

lemma multipliers_nonneg {α : List Coef} (h : multipliers α = true) (k : ℕ) :
    0 ≤ Coef.at' n (α.getD k []) := by
  simp only [multipliers, Bool.and_eq_true] at h
  by_cases hk : k < α.length
  · have e : α.getD k [] = α[k] := by simp [List.getD, hk]
    rw [e]
    exact Coef.at_nonneg (Nat.cast_nonneg n) (List.all_eq_true.mp h.1 _ (List.getElem_mem hk))
  · have e : α.getD k [] = [] := by simp [List.getD, Nat.le_of_not_lt hk]
    rw [e]
    rfl

lemma multipliers_pos {α : List Coef} (h : multipliers α = true) :
    0 < Coef.at' n (α.getD 0 []) := by
  simp only [multipliers, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h,p⟩ := h
  rcases α with _|⟨q,α⟩
  · simp at p
  simp only [List.getD_cons_zero] at p ⊢
  rcases q with _|⟨z,q⟩
  · simp at p
  simp only [List.getD_cons_zero] at p
  have hq := List.all_eq_true.mp h (z::q) List.mem_cons_self
  simp only [List.all_cons, Bool.and_eq_true] at hq
  have a : 0 ≤ Coef.at' (n:ℝ) q := Coef.at_nonneg (Nat.cast_nonneg n) hq.2
  have b : (0:ℝ) < z := by exact_mod_cast p
  rw [Coef.at_cons]
  positivity

/-- Write a nonnegative sum over the complemented polynomial in terms of
the coefficients of the original one. -/
theorem moved_nonneg {m : ℕ} (h : Transferred 5 q f (d+m) P Q g) {l' : Combination}
    (hl : inGrid f d (l.map Prod.fst) = true) (hl' : inGrid 5 q (l'.map Prod.fst) = true)
    (hv : 0 ≤ value Q m n l) (he : agrees (moved q g l) l'.encode = true) :
    0 ≤ value P 0 n l' := by
  obtain ⟨w,hw,st⟩ := coordinates_steps (f := 5) (by decide) q P n
  exact agrees_nonneg ⟨_,hv,moved_rep hw st h hl⟩ (combination_rep (m := 0) hw st hl') he

def total (l : List Combination) : Packed := sumWith (·+·) 0 l Combination.encode

lemma total_positive (hw : Coordinates 5 5 q P w) (st : Packed.Steps n w) {l : List Combination}
    (hl : ∀ p ∈ l, inGrid 5 q (p.map Prod.fst) = true ∧ 0 ≤ value P 0 n p) :
    PositiveCode w (total l) := by
  induction l with
  | nil => exact ⟨0,le_rfl,Packed.zero_rep _⟩
  | cons p t ih =>
    obtain ⟨g,v⟩ := hl p List.mem_cons_self
    exact PositiveCode.add ⟨_,v,combination_rep (m := 0) hw st g⟩
      (ih fun q hq => hl q (List.mem_cons_of_mem p hq))

/-- The integer identity bounds the value for all sizes at once. -/
theorem value_le {U V : Coef} {α : List Coef} {l : List Combination}
    {z : List (Tab × Bool × Coef)} (h : Feasible 5 q r P Q S F)
    (hl : ∀ p ∈ l, inGrid 5 q (p.map Prod.fst) = true ∧ 0 ≤ value P 0 n p)
    (gz : inGrid 5 q (z.map Prod.fst) = true) (hα : multipliers α = true)
    (he : agrees (total l + relations z) (gapCode q U V α) = true) :
    Coef.at' n V * F ≤ Coef.at' n U := by
  obtain ⟨c,hc⟩ := h.moments
  obtain ⟨w,hw,st⟩ := coordinates_steps (f := 5) (by decide) q P n
  have pz : PositiveCode w (relations z) := ⟨0,le_rfl,relations_rep h.toShape hw st gz⟩
  have nn := agrees_nonneg ((total_positive hw st hl).add pz)
    (gap_rep h.toShape hw st hc (h.merged hc) U V α) he
  rw [← sum_mul] at nn
  have pos : 0 < ∑ k ∈ range 6, Coef.at' n (α.getD k []) * c k := by
    refine sum_pos' (fun k _ => mul_nonneg (multipliers_nonneg hα k) (hc.2.1 k))
      ⟨0,by simp,?_⟩
    rw [hc.1, mul_one]
    exact multipliers_pos hα
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right nn pos)

end
end B26.Color.AllSizes
