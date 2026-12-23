import FamilyBound

/-!
# Class lemmas for either parity of the doubled degree

Exchange of the two copies changes the sign of a coefficient if the
doubled degree is odd and keeps it if the degree is even. The lemmas that
read a certificate only use that every entry of the class list has the
right value, so this is stated once for both parities.
-/

namespace B26.Color
open Finset B26.Fock Polynomial Packed
noncomputable section

variable {P Q S G : Poly Three} {p q r : ℕ} {C : Classes}

/-- Every entry of the class list has the value of its representative up to the sign. -/
def Classes.Fits (C : Classes) (p q : ℕ) (P : Poly Three) : Prop :=
  C.entries.map Prod.fst = grid p p q ∧
    ∀ x ∈ C.entries, realCoeff P x.1 = x.2.1 * C.weight P x.2.2

lemma Classes.fits_odd (hC : C.valid p q = true) (h : Shape p q r P Q S) (hp : Odd p) :
    C.Fits p q P := by
  have hC' := hC
  simp only [Classes.valid, Bool.and_eq_true, decide_eq_true_eq] at hC'
  exact ⟨hC'.1.1, fun x hx => Classes.entry_value hC h hp hx⟩

/-- For an even doubled degree all versions of a table have the same coefficient. -/
def Classes.evenCorrect (C : Classes) (x : (Tab × ℤ × ℕ) × (ℕ × ℕ)) : Bool :=
  decide ((version x.2.1 x.1.1).1 = C.rep x.1.2.2) && decide (x.1.2.1 = 1)

def Classes.validEven (p q : ℕ) (C : Classes) : Bool :=
  decide (C.entries.map Prod.fst = grid p p q) && decide (C.entries.length = C.paths.length) &&
    (C.entries.zip C.paths).all C.evenCorrect

lemma Shape.cols_coeff_even (h : Shape p q r P Q S) (hp : Even p) {t : Tab}
    (ht : t ∈ grid p p q) : realCoeff P t.changeCols = realCoeff P t := by
  have e : tabCoeff P t.changeCols = tabCoeff P t := by
    refine table_unique (grid p p q).toFinset (fun s => tabCoeff P s.changeCols)
      (fun s => tabCoeff P s) ?_ t (List.mem_toFinset.mpr ht)
    intro A
    have g := h.swap A
    rw [h.expansion, reindex_grid _ Tab.changeCols Tab.changeCols_twice changeCols_grid,
      h.expansion] at g
    simp only [Tab.power_cols, (hp.mul_right p).neg_one_pow, one_mul] at g ⊢
    exact g
  simp only [realCoeff, tabCoeff] at e ⊢
  rw [e]

lemma version_even (h : Shape p q r P Q S) (hp : Even p) {t : Tab} (ht : t ∈ grid p p q) (k : ℕ) :
    realCoeff P t = realCoeff P (version k t).1 := by
  have c {t : Tab} (ht : t ∈ grid p p q) : realCoeff P t = realCoeff P t.changeCols :=
    (h.cols_coeff_even hp ht).symm
  have f {t : Tab} (ht : t ∈ grid p p q) : realCoeff P t = realCoeff P t.flip :=
    (h.flip_coeff ht).symm
  have hc := changeCols_grid ht
  have hf := flip_grid ht
  have hcf := flip_grid hc
  have hfc := changeCols_grid hf
  have hfcf := flip_grid hfc
  match k with
  | 0 => rfl
  | 1 => exact c ht
  | 2 => exact f ht
  | 3 => exact (c ht).trans (f hc)
  | 4 => exact (f ht).trans (c hf)
  | 5 => exact (c ht).trans ((f hc).trans (c hcf))
  | 6 => exact (f ht).trans ((c hf).trans (f hfc))
  | k+7 => exact (f ht).trans ((c hf).trans ((f hfc).trans (c hfcf)))

lemma Classes.fits_even (hC : C.validEven p q = true) (h : Shape p q r P Q S) (hp : Even p) :
    C.Fits p q P := by
  simp only [validEven, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hC
  obtain ⟨⟨hg,hl⟩,hc⟩ := hC
  refine ⟨hg, fun x hx => ?_⟩
  have ht : x.1 ∈ grid p p q := hg ▸ List.mem_map_of_mem hx
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hx
  have hz : (C.entries[i],C.paths[i]'(hl ▸ hi)) ∈ C.entries.zip C.paths := by
    rw [← List.getElem_zip (h := by simpa [← hl] using hi)]
    exact List.getElem_mem _
  have k := hc _ hz
  simp only [evenCorrect, Bool.and_eq_true, decide_eq_true_eq] at k
  rw [version_even h hp ht (C.paths[i]'(hl ▸ hi)).1, k.1, k.2, Int.cast_one, one_mul]
  rfl

lemma Classes.Fits.codes (hC : C.Fits p q P) {R : ℕ} {F : Tab → Packed}
    {G : Tab → ℤ[X]} (h : ∀ t ∈ grid p p q, Codes (F t) (G t)) :
    Codes (gather R C F) (gatherPoly R C G) := by
  refine Codes.sum fun x hx => ?_
  have ht : x.1 ∈ grid p p q := hC.1 ▸ List.mem_map_of_mem hx
  by_cases z : x.2.1 = 0
  · simpa [z] using Codes.zero
  · simpa [z] using (h _ ht).mul (Codes.term (R*x.2.2) x.2.1)

lemma Classes.Fits.value (hC : C.Fits p q P) {R : ℕ} (hR : 0 < R) {G : Tab → ℤ[X]}
    (hG : ∀ t ∈ grid p p q, (G t).natDegree ≤ R-1) (x : ℝ) :
    form (layer R x (C.weight P)) (gatherPoly R C G) = ∑ t ∈ (grid p p q).toFinset,
      (G t).eval₂ (Int.castRingHom ℝ) x * realCoeff P t := by
  rw [gatherPoly, form_sum, List.sum_toFinset _ (show (grid p p q).Nodup from tables_nodup ..),
    ← hC.1, List.map_map, ← sumWith_add]
  refine sumWith_congr (β := ℝ) fun y hy => ?_
  have ht : y.1 ∈ grid p p q := hC.1 ▸ List.mem_map_of_mem hy
  have e := hC.2 _ hy
  dsimp only [Function.comp]
  rw [e]
  split
  next z => simp [z]
  next z =>
    rw [form_layer_mul (hG _ ht) (e := 0) (by omega) rfl]
    ring

variable {c : Packed} {h : ℤ[X]}

theorem Classes.Fits.moved (hC : C.Fits p q P) {R f : ℕ} (hR : 0 < R) {g : Tab → Tab}
    (hg : ∀ t ∈ grid p p q, (g t).corner ∈ corners p f)
    (hc : Codes c h) (hr : c.inRange (R*box p f) = true) (x : ℝ) :
    Represents (layer R x (C.weight P)) (readMoved R p f C g c)
      (form (layer R x (cornerWeight P p q f g)) h) := by
  have hb : 0 < box p f := by unfold box; positivity
  have d := degree_of_range hc hr (Nat.mul_pos hR hb)
  have k := (hC.codes (R := R)
    (G := fun t => blockPoly R (R*(g t).corner.place p f) h)
    fun t ht => cornerBlock_codes hc hr (hg t ht)).represents (layer R x (C.weight P))
  rw [hC.value hR (fun t _ => blockPoly_degree _ _ _)] at k
  rw [form_cornerWeight hg d]
  simp only [blockPoly_value] at k
  exact k

theorem Classes.Fits.fixed (hC : C.Fits p q P) {R K : ℕ} (hR : 0 < R) (hK : K ≤ R)
    {cs : ℕ → Packed} {hs' : ℕ → ℤ[X]} (hc : ∀ e < K, Codes (cs e) (hs' e))
    (hr : ∀ e < K, (cs e).inRange (box p p*1) = true) (x : ℝ) :
    Represents (layer R x (C.weight P))
      (readFixed R p C ((List.range K).map fun e => (cs e).lift (box p p*1)))
      (∑ e ∈ range K, x^e * form (spread p p (fixWeight P p p q)) (hs' e)) := by
  have hb : 0 < box p p*1 := by unfold box; positivity
  have k := (hC.codes (R := R)
    (F := fun t => sumWith (·+·) 0 (List.range ((List.range K).map
      fun e => (cs e).lift (box p p*1)).length) fun e => Packed.term e
        (forcedDigit p p (((List.range K).map fun e => (cs e).lift (box p p*1)).getD e 0) 0
          t.corner * (t.fac : ℤ))) (G := _)
    fun t ht => Codes.sum fun _ _ => Codes.term ..).represents (layer R x (C.weight P))
  rw [hC.value hR (fun t _ => ?_)] at k
  · refine (congrArg (Represents (layer R x (C.weight P)) (readFixed R p C _)) ?_).mp k
    have s : ∀ e ∈ range K, x^e * form (spread p p (fixWeight P p p q)) (hs' e) =
        ∑ t ∈ (grid p p q).toFinset, x^e * (((hs' e).coeff (t.corner.place p p) : ℝ) *
          (t.fac * realCoeff P t)) := by
      intro e he
      have he := mem_range.mp he
      rw [form_spread _ (degree_of_range (hc e he) (hr e he) hb), ← mul_sum]
      congr 1
      rw [← sum_fits p p q fun t => ((hs' e).coeff (t.corner.place p p) : ℝ) *
        (t.fac * realCoeff P t)]
      refine sum_congr rfl fun s _ => ?_
      rw [sum_range_one, mul_zero, add_zero, fixWeight]
      split
      · rfl
      · rw [mul_zero]
    rw [sum_congr rfl s, sum_comm]
    refine sum_congr rfl fun t ht => ?_
    rw [sumWith_range, eval₂_finsetSum, sum_mul, List.length_map, List.length_range]
    refine sum_congr rfl fun e he => ?_
    have he := mem_range.mp he
    obtain ⟨a,b,c,d⟩ := mem_corners.mp (corner_mem (List.mem_toFinset.mp ht))
    have g : ((List.range K).map fun e => (cs e).lift (box p p*1)).getD e 0 =
        (cs e).lift (box p p*1) := by simp [List.getD, he]
    rw [g, forcedDigit_eq, cornerDigit_eq (hc e he) (hr e he) one_pos a b c d, mul_zero, add_zero,
      eval₂_monomial]
    simp only [eq_intCast]
    push_cast
    ring
  · rw [sumWith_range]
    refine natDegree_sum_le_of_forall_le _ _ fun e he => (natDegree_monomial_le _).trans ?_
    have := mem_range.mp he
    rw [List.length_map, List.length_range] at this
    omega

variable {K L R B δ : ℕ}

lemma Classes.Fits.fixedPart (hC : C.Fits p q P)
    (hR : 0 < R) (hK : K ≤ R) {l : Part} (hl : fixedPart B K R p C l = true) (x : ℝ) :
    Represents (layer R x (C.weight P)) ⟨l.code,B⟩
      (sumWith (·+·) 0 l.rows (rowValue K (fixPoly p p) (spread p p (fixWeight P p p q)) x)) := by
  simp only [Color.fixedPart, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hl
  rw [← totalPoly_value]
  exact fits_represents (hC.fixed hR hK
    (fun e _ => totalCode_codes (fixCode_codes p p) l.rows e) hl.1 x) hl.2

lemma Classes.Fits.movedPart (hC : C.Fits p q P)
    (hR : 0 < R) (hK : 0 < K) (hL : 0 < L) (hKL : Room δ K L R) {f m n : ℕ} {E : ℤ} {g : Tab → Tab}
    (hm : (m:ℤ) = p+f+E+δ*n) (ht : TransferredAll p q f m P G g)
    (hg : ∀ t ∈ grid p p q, (g t).corner ∈ corners p f) {l : Part}
    (hl : movedPart B K L R p f δ C g E l = true) :
    Represents (layer R (n:ℝ) (C.weight P)) ⟨l.code,B⟩
      (sumWith (·+·) 0 l.rows (rowValue K (growPoly p f) (spread p f (growWeight G p f m)) n)) := by
  simp only [Color.movedPart, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hl
  obtain ⟨⟨h1,h2⟩,h3⟩ := hl
  rw [← totalPoly_value, ← move_value hm hR hK hKL ht hg
    (fun e _ => totalCode_codes (growCode_codes p f) l.rows e) h1 hL]
  refine fits_represents (hC.moved hR hg (moveCode_codes R p f fun s => ?_)
    h2 n) h3
  have k := cellCode_codes p f L δ E ((List.range K).map fun e =>
    (totalCode K (growCode p f) l.rows e).lift (box p f*L)) s
  rwa [List.length_map, List.length_range] at k

end
end B26.Color
