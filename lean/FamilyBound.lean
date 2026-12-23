import GapCode

/-!
# The bound from checked parts

A certificate has tests for the original polynomial and for the two
polynomials obtained by exchanging particles and holes. Every row of
every test belongs to one part. The arrays of the parts add up to the
array of the gap. This proves the bound for all sizes at once.
-/

namespace B26.Color
open Finset Polynomial Packed

/-- The tables of a test have the right margins and the same rows. -/
def PackedTest.shaped (p f d : ℕ) (a : PackedTest) : Bool :=
  a.tabs.all fun u => decide (u.cols = margins p f d ∧ u.rows = a.slots)

/-- All rows of all tests, in order. -/
def allRows (l : List PackedTest) : TestRows :=
  l.flatMap fun a => (List.range a.tabs.length).map fun i => (a,i)

noncomputable section
variable {P Q S G : Poly Three} {p q r K : ℕ} {c : ℕ → ℝ} {F : ℝ}

lemma FormNonneg.scaled {n : ℕ} {V : ℕ → ℕ → ℝ} (h : FormNonneg n V) (s : ℕ → ℝ) :
    FormNonneg n fun i j => s i * s j * V i j := by
  intro v
  refine (h fun i => v i * s i).trans (le_of_eq ?_)
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma tab_mem {a : PackedTest} {i : ℕ} (h : i < a.tabs.length) : a.tab i ∈ a.tabs := by
  simp only [PackedTest.tab, List.getD, h, List.getElem?_eq_getElem, Option.getD_some]
  exact List.getElem_mem h

lemma rows_sum (l : List PackedTest) (f : PackedTest × ℕ → ℝ) :
    sumWith (·+·) 0 (allRows l) f =
      sumWith (·+·) 0 l fun a => ∑ i ∈ range a.tabs.length, f (a,i) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e : allRows (a::l) = (List.range a.tabs.length).map (fun i => (a,i)) ++ allRows l := rfl
    rw [e, sumWith_add, List.map_append, List.sum_append, ← sumWith_add (allRows l), ih,
      List.map_map]
    change _ = ∑ i ∈ range a.tabs.length, f (a,i) + _
    rw [← sumWith_range, sumWith_add (List.range _)]
    rfl

lemma allRows_nonneg {l : List PackedTest} {f : PackedTest × ℕ → ℝ}
    (h : ∀ a ∈ l, 0 ≤ ∑ i ∈ range a.tabs.length, f (a,i)) :
    0 ≤ sumWith (·+·) 0 (allRows l) f := by
  rw [rows_sum, sumWith_add]
  refine List.sum_nonneg fun x hx => ?_
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  exact h a ha

theorem fixed_row (hp : Positive G) (hb : bidegree p p q G) (hr : Hermitian G)
    {a : PackedTest} (hv : a.valid K = true) (hs : a.shaped p p q = true) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ ∑ i ∈ range a.tabs.length,
      rowValue K (fixPoly p p) (spread p p (fixWeight G p p q)) x (a,i) := by
  have t : ∀ i < a.tabs.length, (a.tab i).cols = margins p p q ∧ (a.tab i).rows = a.slots :=
    fun i hi => of_decide_eq_true (List.all_eq_true.mp hs _ (tab_mem hi))
  have v : ∀ i < a.tabs.length, ∀ j < a.tabs.length,
      form (spread p p (fixWeight G p p q)) (fixPoly p p (a.tab i) (a.tab j)) =
        (a.tab i).fac * (a.tab j).fac * gramPair G (a.tab i) (a.tab j) :=
    fun i hi j hj => fixPoly_value (t i hi).1 (t j hj).1
  refine PackedTest.value_nonneg (poly := fixPoly p p) hv hx ?_ ?_
  · intro u
    refine ((gramPair_form hp a.slots a.tab fun i hi => (t i hi).2).scaled
      (fun i => ((a.tab i).fac : ℝ)) u).trans (le_of_eq ?_)
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    dsimp only
    rw [v i (mem_range.mp hi) j (mem_range.mp hj)]
  · intro i hi j hj
    rw [v i hi j hj, v j hj i hi, gramPair_symm hb hr (t i hi).1 (t j hj).1]
    ring

theorem grown_row {f d m n : ℕ} (hm : m = d+n) (hp : Positive G) (hb : bidegree p f m G)
    (hr : Hermitian G) {a : PackedTest} (hv : a.valid K = true) (hs : a.shaped p f d = true)
    {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ ∑ i ∈ range a.tabs.length,
      rowValue K (growPoly p f) (spread p f (growWeight G p f m)) x (a,i) := by
  have t : ∀ i < a.tabs.length, ((a.tab i).growTop n).cols = margins p f m ∧
      (a.tab i).rows = a.slots := by
    intro i hi
    obtain ⟨c,r⟩ := of_decide_eq_true (List.all_eq_true.mp hs _ (tab_mem hi))
    have e : (a.tab i).u.c+(a.tab i).v.c+(a.tab i).w.c = d := congrArg Row.c c
    have e1 : (a.tab i).u.a+(a.tab i).v.a+(a.tab i).w.a = p := congrArg Row.a c
    have e2 : (a.tab i).u.b+(a.tab i).v.b+(a.tab i).w.b = f := congrArg Row.b c
    refine ⟨Row.ext e1 e2 ?_,r⟩
    change (a.tab i).u.c+n+(a.tab i).v.c+(a.tab i).w.c = m
    omega
  have v : ∀ i < a.tabs.length, ∀ j < a.tabs.length,
      form (spread p f (growWeight G p f m)) (growPoly p f (a.tab i) (a.tab j)) =
        (a.tab i).topFac * (a.tab j).topFac *
          gramPair G ((a.tab i).growTop n) ((a.tab j).growTop n) :=
    fun i hi j hj => growPoly_value (t i hi).1 (t j hj).1 ((t i hi).2.trans (t j hj).2.symm)
  refine PackedTest.value_nonneg (poly := growPoly p f) hv hx ?_ ?_
  · intro u
    have fn : FormNonneg a.tabs.length fun i j =>
        gramPair G ((a.tab i).growTop n) ((a.tab j).growTop n) := by
      refine gramPair_form hp ⟨a.slots.a+n,a.slots.b,a.slots.c⟩ (fun i => (a.tab i).growTop n)
        fun i hi => ?_
      have r := (t i hi).2
      have r1 : (a.tab i).u.a+(a.tab i).u.b+(a.tab i).u.c = a.slots.a := congrArg Row.a r
      have r2 : (a.tab i).v.size = a.slots.b := congrArg Row.b r
      have r3 : (a.tab i).w.size = a.slots.c := congrArg Row.c r
      refine Row.ext ?_ r2 r3
      change (a.tab i).u.a+(a.tab i).u.b+((a.tab i).u.c+n) = a.slots.a+n
      omega
    refine (fn.scaled (fun i => ((a.tab i).topFac : ℝ)) u).trans (le_of_eq ?_)
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    dsimp only
    rw [v i (mem_range.mp hi) j (mem_range.mp hj)]
  · intro i hi j hj
    rw [v i hi j hj, v j hj i hi, gramPair_symm hb hr (t i hi).1 (t j hj).1]
    ring

end

/-- A group of rows and the computed array, as one integer. -/
structure Part where
  rows : TestRows
  code : ℤ

def fixedPart (B K R p : ℕ) (C : Classes) (l : Part) : Bool :=
  (List.range K).all (fun e => (totalCode K (fixCode p p) l.rows e).inRange (box p p*1)) &&
    fits B (readFixed R p C
      ((List.range K).map fun e => (totalCode K (fixCode p p) l.rows e).lift (box p p*1))) l.code

def movedPart (B K L R p f δ : ℕ) (C : Classes) (g : Tab → Tab) (E : ℤ) (l : Part) : Bool :=
  (List.range K).all (fun e => (totalCode K (growCode p f) l.rows e).inRange (box p f*L)) &&
    (movedCode K L R p f δ E l.rows).inRange (R*box p f) &&
    fits B (readMoved R p f C g (movedCode K L R p f δ E l.rows)) l.code

/-- The parts contain every row once. -/
def covers (l : List Part) (t : List PackedTest) : Prop := (l.map Part.rows).flatten = allRows t

def partSum (B : ℕ) (l : List Part) : Packed := sumWith (·+·) 0 l fun a => ⟨a.code,B⟩

noncomputable section
variable {P Q S G : Poly Three} {p q r K L R B δ : ℕ} {c : ℕ → ℝ} {F : ℝ}

lemma fixedPart_represents {C : Classes} (hC : C.valid p q = true) (h : Shape p q r P Q S)
    (hp : Odd p)
    (hR : 0 < R) (hK : K ≤ R) {l : Part} (hl : fixedPart B K R p C l = true) (x : ℝ) :
    Represents (layer R x (C.weight P)) ⟨l.code,B⟩
      (sumWith (·+·) 0 l.rows (rowValue K (fixPoly p p) (spread p p (fixWeight P p p q)) x)) := by
  simp only [fixedPart, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hl
  rw [← totalPoly_value]
  exact fits_represents (readFixed_represents hC h hp hR hK
    (fun e _ => totalCode_codes (fixCode_codes p p) l.rows e) hl.1 x) hl.2

lemma movedPart_represents {C : Classes} (hC : C.valid p q = true) (h : Shape p q r P Q S)
    (hp : Odd p)
    (hR : 0 < R) (hK : 0 < K) (hL : 0 < L) (hKL : Room δ K L R) {f m n : ℕ} {E : ℤ} {g : Tab → Tab}
    (hm : (m:ℤ) = p+f+E+δ*n) (ht : TransferredAll p q f m P G g)
    (hg : ∀ t ∈ grid p p q, (g t).corner ∈ corners p f) {l : Part}
    (hl : movedPart B K L R p f δ C g E l = true) :
    Represents (layer R (n:ℝ) (C.weight P)) ⟨l.code,B⟩
      (sumWith (·+·) 0 l.rows (rowValue K (growPoly p f) (spread p f (growWeight G p f m)) n)) := by
  simp only [movedPart, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hl
  obtain ⟨⟨h1,h2⟩,h3⟩ := hl
  rw [← totalPoly_value, ← move_value hm hR hK hKL ht hg
    (fun e _ => totalCode_codes (growCode_codes p f) l.rows e) h1 hL]
  refine fits_represents (readMoved_represents hC h hp hR hg (moveCode_codes R p f fun s => ?_)
    h2 n) h3
  have k := cellCode_codes p f L δ E ((List.range K).map fun e =>
    (totalCode K (growCode p f) l.rows e).lift (box p f*L)) s
  rwa [List.length_map, List.length_range] at k

/-- The arrays of all parts represent a nonnegative number. -/
lemma parts_represent {w : ℕ → ℝ} {l : List Part} {t : List PackedTest}
    {f : PackedTest × ℕ → ℝ} (hc : covers l t)
    (hl : ∀ a ∈ l, Represents w ⟨a.code,B⟩ (sumWith (·+·) 0 a.rows f)) :
    Represents w (partSum B l) (sumWith (·+·) 0 (allRows t) f) := by
  have e : sumWith (·+·) 0 (allRows t) f = sumWith (·+·) 0 l fun a => sumWith (·+·) 0 a.rows f := by
    rw [← hc]
    simp only [sumWith_add, List.map_flatten, List.sum_flatten, List.map_map]
    rfl
  rw [e]
  exact Packed.sumWith_rep hl

/-- Checked parts prove the bound for all sizes with the given first case.
Any array whose value is zero may be added. -/
theorem family_le_add {C : Classes} (hC : C.valid p q = true) {r₀ n : ℕ}
    (h : Feasible p q (r₀+δ*n) P Q S F) (hp : Odd p) (hq : Odd q)
    (hR : 0 < R) (hK : 0 < K) (hL : 0 < L) (hKL : Room δ K L R)
    {T T' T'' : List PackedTest} {l l' l'' : List Part}
    (valid : ∀ a ∈ T, a.valid K = true ∧ a.shaped p p q = true)
    (valid' : ∀ a ∈ T', a.valid K = true ∧ a.shaped p p (p+r₀) = true)
    (valid'' : ∀ a ∈ T'', a.valid K = true ∧ a.shaped p q (q+r₀) = true)
    (cov : covers l T) (cov' : covers l' T') (cov'' : covers l'' T'')
    (hl : ∀ a ∈ l, fixedPart B K R p C a = true)
    (hl' : ∀ a ∈ l', movedPart B K L R p p δ C id (r₀-p) a = true)
    (hl'' : ∀ a ∈ l'', movedPart B K L R p q δ C Tab.rot (r₀-p) a = true)
    {U V : Coef} {α : List Coef} (hα : multipliers α = true)
    (small : ((grid p p q).all fun t => (gapTerm U V α t).length.ble R) = true)
    {Z : Packed} (hZ : Represents (layer R (n:ℝ) (C.weight P)) Z 0)
    (he : agrees (partSum B l + partSum B l' + partSum B l'' + Z) (gapArray R C U V α) = true) :
    Coef.at' (n:ℝ) V * F ≤ Coef.at' (n:ℝ) U := by
  obtain ⟨c,hc⟩ := h.moments
  have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have a := parts_represent cov fun a ha =>
    fixedPart_represents hC h.toShape hp hR (by unfold Room at hKL; split at hKL <;> omega)
      (hl a ha) (n:ℝ)
  have a' := parts_represent cov' fun a ha =>
    movedPart_represents hC h.toShape hp hR hK hL hKL (n := n) (m := p+(r₀+δ*n)) (by push_cast; ring)
      (h.toShape.transferAllQ hp) (fun t ht => corner_mem ht) (hl' a ha)
  have a'' := parts_represent cov'' fun a ha =>
    movedPart_represents hC h.toShape hp hR hK hL hKL (n := n) (m := q+(r₀+δ*n)) (by push_cast; ring)
      (h.toShape.transferAllS hp hq) (fun t ht => by
        have k := mem_grid_iff.mp ht
        rw [mem_corners]
        change t.u.a ≤ p ∧ t.u.c ≤ q ∧ t.w.a ≤ q ∧ t.w.c ≤ q
        omega) (hl'' a ha)
  have pos := allRows_nonneg fun a ha =>
    fixed_row h.pos h.weight h.realP (valid a ha).1 (valid a ha).2 n0
  have pos' := allRows_nonneg fun a ha =>
    grown_row (n := δ*n) (m := p+(r₀+δ*n)) (by ring) h.posQ h.weightQ h.realQ
      (valid' a ha).1 (valid' a ha).2 n0
  have pos'' := allRows_nonneg fun a ha =>
    grown_row (n := δ*n) (m := q+(r₀+δ*n)) (by ring) h.posS h.weightS h.realS
      (valid'' a ha).1 (valid'' a ha).2 n0
  have gap := gapArray_represents hC h.toShape hp hc (h.merged hc) hR small (n:ℝ)
  simp only [agrees, Bool.and_eq_true, decide_eq_true_eq] at he
  have total := (((a.add a').add a'').add hZ).eq gap he.1 he.2
  rw [add_zero] at total
  have nn := add_nonneg (add_nonneg pos pos') pos''
  rw [total, ← sum_mul] at nn
  have m : 0 < ∑ k ∈ range (p+1), Coef.at' (n:ℝ) (α.getD k []) * c k := by
    refine sum_pos' (fun k _ => mul_nonneg (multipliers_nonneg hα n k) (hc.2.1 k))
      ⟨0,by simp,?_⟩
    rw [hc.1, mul_one]
    exact multipliers_pos hα n
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right nn m)

theorem family_le {C : Classes} (hC : C.valid p q = true) {r₀ n : ℕ}
    (h : Feasible p q (r₀+δ*n) P Q S F) (hp : Odd p) (hq : Odd q)
    (hR : 0 < R) (hK : 0 < K) (hL : 0 < L) (hKL : Room δ K L R)
    {T T' T'' : List PackedTest} {l l' l'' : List Part}
    (valid : ∀ a ∈ T, a.valid K = true ∧ a.shaped p p q = true)
    (valid' : ∀ a ∈ T', a.valid K = true ∧ a.shaped p p (p+r₀) = true)
    (valid'' : ∀ a ∈ T'', a.valid K = true ∧ a.shaped p q (q+r₀) = true)
    (cov : covers l T) (cov' : covers l' T') (cov'' : covers l'' T'')
    (hl : ∀ a ∈ l, fixedPart B K R p C a = true)
    (hl' : ∀ a ∈ l', movedPart B K L R p p δ C id (r₀-p) a = true)
    (hl'' : ∀ a ∈ l'', movedPart B K L R p q δ C Tab.rot (r₀-p) a = true)
    {U V : Coef} {α : List Coef} (hα : multipliers α = true)
    (small : ((grid p p q).all fun t => (gapTerm U V α t).length.ble R) = true)
    (he : agrees (partSum B l + partSum B l' + partSum B l'') (gapArray R C U V α) = true) :
    Coef.at' (n:ℝ) V * F ≤ Coef.at' (n:ℝ) U :=
  family_le_add hC h hp hq hR hK hL hKL valid valid' valid'' cov cov' cov'' hl hl' hl'' hα small
    (Z := 0) (by simpa using (Packed.Codes.zero.represents (layer R (n:ℝ) (C.weight P))))
    (by
      have z (a : Packed) : a + 0 = a := by
        change (⟨a.code+0,a.bound+0⟩ : Packed) = a
        rw [add_zero, add_zero]
      rwa [z])

end
end B26.Color
