import PolyCode

/-!
# Reading blocks of coefficients

Adding one half of the base to every coefficient makes all digits
positive. Integer division then returns any block of digits exactly.
-/

namespace B26.Color
open Finset Polynomial

section Digits
variable {B : ℤ} {d : ℕ → ℤ}

lemma digits_bound (h0 : ∀ i, 0 ≤ d i) (h1 : ∀ i, d i < B) (n : ℕ) :
    0 ≤ ∑ i ∈ range n, d i * B^i ∧ ∑ i ∈ range n, d i * B^i < B^n := by
  have hb : 0 < B := (h0 0).trans_lt (h1 0)
  refine ⟨sum_nonneg fun i _ => mul_nonneg (h0 i) (by positivity), ?_⟩
  induction n with
  | zero => rw [sum_range_zero, pow_zero]; exact one_pos
  | succ n ih =>
    rw [sum_range_succ, pow_succ]
    have a : d n + 1 ≤ B := h1 n
    have p : 0 ≤ B^n := by positivity
    nlinarith [mul_le_mul_of_nonneg_right a p]

/-- A block of k digits starting at position i. -/
lemma digits_block (h0 : ∀ i, 0 ≤ d i) (h1 : ∀ i, d i < B) {i k n : ℕ} (h : i + k ≤ n) (r : ℤ) :
    (∑ j ∈ range n, d j * B^j + r * B^n) / B^i % B^k = ∑ j ∈ range k, d (i+j) * B^j := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  have hb : 0 < B := (h0 0).trans_lt (h1 0)
  have lo := digits_bound h0 h1 i
  have mid := digits_bound (d := fun j => d (i+j)) (fun j => h0 _) (fun j => h1 _) k
  have a : ∑ j ∈ range k, d (i+j) * B^(i+j) = B^i * ∑ j ∈ range k, d (i+j) * B^j := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by rw [pow_add]; ring
  have b : ∑ j ∈ range m, d (i+k+j) * B^(i+k+j) =
      B^i * (B^k * ∑ j ∈ range m, d (i+k+j) * B^j) := by
    rw [mul_sum, mul_sum]
    exact sum_congr rfl fun _ _ => by rw [pow_add, pow_add]; ring
  have e : ∑ j ∈ range (i+k+m), d j * B^j + r * B^(i+k+m) =
      ∑ j ∈ range i, d j * B^j + B^i * (∑ j ∈ range k, d (i+j) * B^j +
        B^k * (∑ j ∈ range m, d (i+k+j) * B^j + r * B^m)) := by
    rw [sum_range_add, sum_range_add, a, b, pow_add, pow_add]
    ring
  rw [e, Int.add_mul_ediv_left _ _ (pow_ne_zero _ hb.ne'), Int.ediv_eq_zero_of_lt lo.1 lo.2,
    zero_add, Int.add_mul_emod_self_left, Int.emod_eq_of_lt mid.1 mid.2]

end Digits

namespace Packed

/-- Half of the base. -/
def half : ℕ := 2^(bits-1)

/-- The number with n digits all equal to half of the base. -/
def halves (n : ℕ) : ℕ := half * ((base^n - 1) / (base - 1))

lemma base_eq : base = 2^bits := by unfold base; rfl

lemma halves_eq (n : ℕ) : (halves n : ℤ) = ∑ i ∈ range n, (half:ℤ) * (base:ℤ)^i := by
  have h : 2 ≤ base := Nat.le_self_pow (show bits ≠ 0 by decide) 2
  have e : halves n = half * ((base^n - 1) / (base - 1)) := rfl
  rw [e, ← Nat.geomSum_eq h n, Nat.cast_mul, Nat.cast_sum, mul_sum]
  exact sum_congr rfl fun i _ => by rw [Nat.cast_pow]

lemma half_two : (half:ℤ) + half = base := by
  have h : half + half = base := by
    rw [← two_mul, half, base_eq, ← pow_succ']
    exact congrArg (2 ^ ·) (show bits - 1 + 1 = bits by decide)
  exact_mod_cast h

/-- The integer for the k coefficients that start at position i, out of n. -/
def block (n i k : ℕ) (p : Packed) : ℤ :=
  (p.code + halves n) / ((base^i : ℕ) : ℤ) % ((base^k : ℕ) : ℤ) - halves k

lemma block_eq {p : Packed} {f : ℤ[X]} (hc : f.eval (base:ℤ) = p.code)
    (hb : ∀ i, (f.coeff i).natAbs < half) {n i k : ℕ} (h : i + k ≤ n) :
    p.block n i k = ∑ j ∈ range k, f.coeff (i+j) * (base:ℤ)^j := by
  have two := half_two
  have h0 : ∀ j, 0 ≤ f.coeff j + half := fun j => by have := hb j; omega
  have h1 : ∀ j, f.coeff j + half < base := fun j => by have := hb j; omega
  let m := max n (f.natDegree+1)
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le (le_max_left n (f.natDegree+1))
  have s : f.eval (base:ℤ) = ∑ j ∈ range n, f.coeff j * (base:ℤ)^j +
      (∑ j ∈ range l, f.coeff (n+j) * (base:ℤ)^j) * (base:ℤ)^n := by
    rw [eval_eq_sum_range' (n := n+l) (by omega), sum_range_add, sum_mul]
    congr 1
    exact sum_congr rfl fun j _ => by rw [pow_add]; ring
  have t : p.code + halves n = ∑ j ∈ range n, (f.coeff j + half) * (base:ℤ)^j +
      (∑ j ∈ range l, f.coeff (n+j) * (base:ℤ)^j) * (base:ℤ)^n := by
    rw [← hc, s, halves_eq]
    simp only [add_mul, sum_add_distrib]
    ring
  have c (x : ℕ) : ((base^x : ℕ) : ℤ) = (base:ℤ)^x := Nat.cast_pow ..
  rw [block, c, c, t, digits_block h0 h1 h, halves_eq, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by ring

end Packed
end B26.Color
