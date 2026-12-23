import ClassValue
import ParityTransfer

/-!
# Nonnegative combinations of table coefficients, either parity

Checked parts of a certificate prove that an integer combination of the
coefficients of a table expansion is nonnegative.
-/

namespace B26.Color
open Finset B26.Fock Packed
open scoped Polynomial
noncomputable section

/-- An integer combination of table coefficients, as one array. -/
def weightArray (C : Classes) (u : Tab → ℤ) : Packed := gather 1 C fun t => Packed.term 0 (u t)

variable {P Q S : Poly Three} {p q r L B : ℕ} {E : ℤ} {C : Classes}

namespace Classes.Fits

lemma represents (hC : C.Fits p q P) (u : Tab → ℤ) :
    Represents (layer 1 ((0:ℕ):ℝ) (C.weight P)) (weightArray C u)
      (∑ t ∈ (grid p p q).toFinset, (u t : ℝ) * realCoeff P t) := by
  have e := (hC.codes (R := 1) (F := fun t => Packed.term 0 (u t))
    (G := fun t => Polynomial.monomial 0 (u t)) fun t _ => Packed.Codes.term 0 (u t)).represents
      (w := layer 1 ((0:ℕ):ℝ) (C.weight P))
  rw [hC.value one_pos (G := fun t => Polynomial.monomial 0 (u t))
    (fun t _ => Polynomial.natDegree_monomial_le _)] at e
  simpa [weightArray] using e

lemma first_parts (hC : C.Fits p q P) (h : Shape p q r P Q S)
    {T : List PackedTest} {l : List Part}
    (valid : ∀ a ∈ T, a.valid 1 = true ∧ a.shaped p p q = true) (cov : covers l T)
    (hl : ∀ a ∈ l, Color.fixedPart B 1 1 p C a = true) :
    ∃ v, 0 ≤ v ∧ Represents (layer 1 ((0:ℕ):ℝ) (C.weight P)) (partSum B l) v :=
  ⟨_, allRows_nonneg fun a ha =>
    fixed_row h.pos h.weight h.realP (valid a ha).1 (valid a ha).2 (Nat.cast_nonneg 0),
    parts_represent cov fun a ha => hC.fixedPart one_pos le_rfl (hl a ha) _⟩

lemma second_parts (hC : C.Fits p q P) (h : Shape p q r P Q S) (hL : 0 < L)
    (hE : (p:ℤ)+E = r) {T : List PackedTest} {l : List Part}
    (valid : ∀ a ∈ T, a.valid 1 = true ∧ a.shaped p p (p+r) = true) (cov : covers l T)
    (hl : ∀ a ∈ l, Color.movedPart B 1 L 1 p p 0 C id E a = true) :
    ∃ v, 0 ≤ v ∧ Represents (layer 1 ((0:ℕ):ℝ) (C.weight P)) (partSum B l) v :=
  ⟨_, allRows_nonneg fun a ha =>
    grown_row (n := 0) rfl h.posQ h.weightQ h.realQ (valid a ha).1 (valid a ha).2
      (Nat.cast_nonneg 0),
    parts_represent cov fun a ha => hC.movedPart one_pos one_pos hL
      (by unfold Room; simp) (n := 0) (m := p+r) (by push_cast; linarith)
      h.transferQ' (fun t ht => corner_mem ht) (hl a ha)⟩

lemma turned_corner {t : Tab} (ht : t ∈ grid p p q) : t.rot.corner ∈ corners p q := by
  have k := mem_grid_iff.mp ht
  rw [mem_corners]
  change t.u.a ≤ p ∧ t.u.c ≤ q ∧ t.w.a ≤ q ∧ t.w.c ≤ q
  omega

lemma third_parts (hC : C.Fits p q P) (h : Shape p q r P Q S) (hpq : Even (p+q))
    (hL : 0 < L) (hE : (p:ℤ)+E = r) {T : List PackedTest} {l : List Part}
    (valid : ∀ a ∈ T, a.valid 1 = true ∧ a.shaped p q (q+r) = true) (cov : covers l T)
    (hl : ∀ a ∈ l, Color.movedPart B 1 L 1 p q 0 C Tab.rot E a = true) :
    ∃ v, 0 ≤ v ∧ Represents (layer 1 ((0:ℕ):ℝ) (C.weight P)) (partSum B l) v :=
  ⟨_, allRows_nonneg fun a ha =>
    grown_row (n := 0) rfl h.posS h.weightS h.realS (valid a ha).1 (valid a ha).2
      (Nat.cast_nonneg 0),
    parts_represent cov fun a ha => hC.movedPart one_pos one_pos hL
      (by unfold Room; simp) (n := 0) (m := q+r) (by push_cast; linarith)
      (h.transferS' hpq) (fun t ht => turned_corner ht) (hl a ha)⟩

/-- If p+q is odd the parts count negatively. -/
lemma third_parts_neg (hC : C.Fits p q P) (h : Shape p q r P Q S) (hpq : Odd (p+q))
    (hL : 0 < L) (hE : (p:ℤ)+E = r) {T : List PackedTest} {l : List Part}
    (valid : ∀ a ∈ T, a.valid 1 = true ∧ a.shaped p q (q+r) = true) (cov : covers l T)
    (hl : ∀ a ∈ l, Color.movedPart B 1 L 1 p q 0 C Tab.rot E a = true) :
    ∃ v, 0 ≤ v ∧ Represents (layer 1 ((0:ℕ):ℝ) (C.weight P)) (-partSum B l) v := by
  have e := parts_represent (B := B) cov fun a ha => hC.movedPart one_pos one_pos hL
      (by unfold Room; simp) (n := 0) (m := q+r) (by push_cast; linarith)
      (h.transferNeg hpq) (fun t ht => turned_corner ht) (hl a ha)
  have f := e.neg
  rw [show (rowValue 1 (growPoly p q) (spread p q (growWeight (-S) p q (q+r))) ((0:ℕ):ℝ)) =
    fun v => -rowValue 1 (growPoly p q) (spread p q (growWeight S p q (q+r))) ((0:ℕ):ℝ) v from
      funext fun v => rowValue_neg, sumWith_neg, neg_neg] at f
  exact ⟨_, allRows_nonneg fun a ha =>
    grown_row (n := 0) rfl h.posS h.weightS h.realS (valid a ha).1 (valid a ha).2
      (Nat.cast_nonneg 0), f⟩

/-- Three checked groups of parts that add up to an integer array. -/
theorem nonneg (hC : C.Fits p q P)
    {X Y Z : Packed}
    (hX : ∃ v, 0 ≤ v ∧ Represents (layer 1 ((0:ℕ):ℝ) (C.weight P)) X v)
    (hY : ∃ v, 0 ≤ v ∧ Represents (layer 1 ((0:ℕ):ℝ) (C.weight P)) Y v)
    (hZ : ∃ v, 0 ≤ v ∧ Represents (layer 1 ((0:ℕ):ℝ) (C.weight P)) Z v)
    {u : Tab → ℤ} (he : agrees (X+Y+Z) (weightArray C u) = true) :
    0 ≤ ∑ t ∈ (grid p p q).toFinset, (u t : ℝ) * realCoeff P t := by
  obtain ⟨x,x0,hx⟩ := hX
  obtain ⟨y,y0,hy⟩ := hY
  obtain ⟨z,z0,hz⟩ := hZ
  simp only [agrees, Bool.and_eq_true, decide_eq_true_eq] at he
  rw [← ((hx.add hy).add hz).eq (hC.represents u) he.1 he.2]
  exact add_nonneg (add_nonneg x0 y0) z0

end Classes.Fits
end
end B26.Color
