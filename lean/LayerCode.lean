import DigitCode

/-!
# Polynomials with polynomial coefficients

Reserve K consecutive places for the powers of the size parameter. Then
one polynomial in the base stands for a list of polynomials in the size.
-/

namespace B26.Color
open Finset Polynomial

namespace Packed
noncomputable section

/-- Place K*j+e has the weight of the power e of t times v j. -/
def layer (K : ℕ) (t : ℝ) (v : ℕ → ℝ) (n : ℕ) : ℝ := t^(n%K) * v (n/K)

variable {K : ℕ} {t : ℝ} {v : ℕ → ℝ}

lemma layer_place {e : ℕ} (h : e < K) (j : ℕ) : layer K t v (K*j+e) = t^e * v j := by
  rw [layer, Nat.mul_add_mod, Nat.mod_eq_of_lt h, Nat.mul_add_div (Nat.zero_lt_of_lt h),
    Nat.div_eq_of_lt h, add_zero]

/-- The polynomial in the size at position j. -/
def slice (K : ℕ) (t : ℝ) (f : ℤ[X]) (j : ℕ) : ℝ :=
  ∑ e ∈ range K, (f.coeff (K*j+e) : ℝ) * t^e

lemma form_layer (f : ℤ[X]) {n : ℕ} (h : f.natDegree < K*n) :
    form (layer K t v) f = ∑ j ∈ range n, slice K t f j * v j := by
  rw [form_eq _ f h]
  clear h
  induction n with
  | zero => simp
  | succ n ih =>
    rw [mul_add, mul_one, sum_range_add, ih, sum_range_succ, slice, sum_mul]
    congr 1
    refine sum_congr rfl fun e he => ?_
    rw [layer_place (mem_range.mp he)]
    ring

/-- Apply the weights that select position j. -/
lemma slice_eq (hK : 0 < K) (f : ℤ[X]) (j : ℕ) :
    slice K t f j = form (layer K t fun i => if i = j then 1 else 0) f := by
  have h : f.natDegree < K*(f.natDegree+1+j) := by nlinarith
  rw [form_layer f h]
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq']
  rw [if_pos (mem_range.mpr (by omega))]

/-- Two factors, the first only containing powers of the size. -/
lemma form_layer_mul {f g : ℤ[X]} {d e j : ℕ} {z : ℤ} (hf : f.natDegree ≤ d) (h : d+e < K)
    (hg : g = monomial (K*j+e) z) :
    form (layer K t v) (f*g) = f.eval₂ (Int.castRingHom ℝ) t * (z * t^e * v j) := by
  subst hg
  conv_lhs => rw [f.as_sum_range' (d+1) (by omega)]
  rw [eval₂_eq_sum_range' _ (show f.natDegree < d+1 by omega), sum_mul, sum_mul]
  have s (s : Finset ℕ) (h : ℕ → ℤ[X]) : form (layer K t v) (∑ i ∈ s, h i) =
      ∑ i ∈ s, form (layer K t v) (h i) := by
    classical
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih => rw [sum_insert ha, sum_insert ha, form_add, ih]
  rw [s]
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_range.mp hi
  rw [monomial_mul_monomial, form_monomial, show i+(K*j+e) = K*j+(i+e) by ring,
    layer_place (by omega), pow_add]
  push_cast
  simp only [eq_intCast]
  ring

lemma form_finset {w : ℕ → ℝ} {α : Type} (s : Finset α) (h : α → ℤ[X]) :
    form w (∑ i ∈ s, h i) = ∑ i ∈ s, form w (h i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, form_add, ih]

lemma form_zmul (w : ℕ → ℝ) (z : ℤ) (f : ℤ[X]) : form w (C z * f) = z * form w f := by
  conv_lhs => rw [f.as_sum_range]
  rw [mul_sum, form_finset, form_eq w f (Nat.lt_succ_self _), mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [C_mul_monomial, form_monomial]
  push_cast
  ring

end

lemma Codes.zmul {p : Packed} {f : ℤ[X]} (z : ℤ) (h : Codes p f) : Codes (p.zmul z) (C z * f) := by
  refine ⟨by rw [eval_mul, eval_C, h.1]; rfl, (length_mul _ _).trans ?_⟩
  rw [← monomial_zero_left, length_monomial]
  exact Nat.mul_le_mul_left _ h.2

lemma Codes.coeff_lt {p : Packed} {f : ℤ[X]} (h : Codes p f) (hb : p.bound < half) (i : ℕ) :
    (f.coeff i).natAbs < half := by
  refine lt_of_le_of_lt ?_ (h.2.trans_lt hb)
  by_cases hi : i ∈ f.support
  · exact single_le_sum (f := fun i => (f.coeff i).natAbs) (fun _ _ => Nat.zero_le _) hi
  · rw [notMem_support_iff.mp hi]
    exact Nat.zero_le _

lemma Codes.digit {p : Packed} {f : ℤ[X]} (h : Codes p f) (hb : p.bound < half) {n i : ℕ}
    (hi : i < n) : p.block n i 1 = f.coeff i := by
  rw [block_eq h.1 (h.coeff_lt hb) (by omega), sum_range_one, add_zero, pow_zero, mul_one]

end Packed
end B26.Color
