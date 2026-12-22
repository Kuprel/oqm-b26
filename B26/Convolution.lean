import B26.Constant
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.LinearCombination

/-!
A positive expansion of Yang's proposed constant in terms of even
marginals of an odd form. All identities include the boundary cases.
-/
namespace B26
open Finset
noncomputable section

private lemma vandermonde (a b k : ℕ) :
    (a+b).choose k = ∑ i ∈ range (k+1), a.choose i * b.choose (k-i) := by
  rw [Nat.add_choose_eq]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => a.choose i * b.choose j) k

private lemma shifted (a b c k : ℕ) (hk : k ≤ a) :
    (a+b+c-k).choose (a-k) * c.choose k =
    ∑ i ∈ range (a+1), (a+b).choose i * c.choose (a-i) * (a-i).choose k := by
  by_cases hc : k ≤ c
  · rw [show a+b+c-k = a+b+(c-k) by omega, vandermonde, sum_mul]
    refine Eq.trans ?_ (sum_subset (range_mono (show a-k+1 ≤ a+1 by omega)) ?_)
    · refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      rw [mul_assoc _ (c.choose (a-i)), Nat.choose_mul (show k ≤ a-i by omega),
        show a-i-k = a-k-i by omega]
      ring
    intro i ha hi
    rw [mem_range] at ha hi
    rw [Nat.choose_eq_zero_of_lt (show a-i < k by omega), mul_zero]
  rw [Nat.choose_eq_zero_of_lt (by omega : c < k), mul_zero]
  symm
  refine sum_eq_zero fun i _ => ?_
  rcases lt_or_ge c (a-i) with h|h
  · rw [Nat.choose_eq_zero_of_lt h, mul_zero, zero_mul]
  rw [Nat.choose_eq_zero_of_lt (by omega : a-i < k), mul_zero]

private lemma middle (b j a : ℕ) (hj : j ≤ a) :
    ∑ k ∈ range (a+1), b.choose k * j.choose k = (b+j).choose j := by
  rw [vandermonde]
  symm
  refine Eq.trans ?_ (sum_subset (range_mono (Nat.succ_le_succ hj)) ?_)
  · exact sum_congr rfl fun k hk => by
      rw [Nat.choose_symm (mem_range_succ_iff.mp hk)]
  intro i _ hi
  rw [mem_range] at hi
  rw [Nat.choose_eq_zero_of_lt (show j < i by omega), mul_zero]

theorem choose_triple_sum (a b c : ℕ) :
    ∑ k ∈ range (a+1), b.choose k * ((a+b+c-k).choose (a-k) * c.choose k) =
      (a+b).choose a * (a+c).choose a := by
  calc
    _ = ∑ k ∈ range (a+1), ∑ i ∈ range (a+1),
        (a+b).choose i * c.choose (a-i) * (b.choose k * (a-i).choose k) := by
      refine sum_congr rfl fun k hk => ?_
      rw [shifted _ _ _ _ (mem_range_succ_iff.mp hk), mul_sum]
      exact sum_congr rfl fun i _ => by ring
    _ = _ := by
      rw [sum_comm, vandermonde a c, mul_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [← mul_sum, middle b _ a (Nat.sub_le _ _),
        show b+(a-i) = a+b-i by rw [mem_range] at hi; omega,
        mul_right_comm _ (c.choose (a-i)), ← Nat.choose_mul (mem_range_succ_iff.mp hi)]
      ring

def cutWeight (b c k : ℕ) : ℝ :=
  (b.choose k : ℝ) * (c.choose k : ℝ) / ((b+c+k).choose k : ℝ)

lemma cutWeight_nonneg (b c k : ℕ) : 0 ≤ cutWeight b c k := by
  unfold cutWeight
  positivity

@[simp] lemma cutWeight_zero (b c : ℕ) : cutWeight b c 0 = 1 := by
  simp [cutWeight]

theorem yang_convolution (a b c : ℕ) :
    ∑ k ∈ range (a+1), cutWeight b c k * yang k (a-k) (b+c) = yang a b c := by
  rw [yang_choose a b c, eq_div_iff, sum_mul]
  · rw [← Nat.cast_mul, ← choose_triple_sum, Nat.cast_sum]
    refine sum_congr rfl fun k hk => ?_
    have hka := mem_range_succ_iff.mp hk
    have h1 : 0 < ((b+c+k).choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
    have h2 : 0 < ((a+b+c).choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
    have he : ((a+b+c).choose a : ℝ) * (a.choose k : ℝ) =
        ((a+b+c).choose k : ℝ) * ((a+b+c-k).choose (a-k) : ℝ) := by
      exact_mod_cast Nat.choose_mul hka
    rw [cutWeight, yang_choose, Nat.add_sub_of_le hka, Nat.add_comm k (b+c),
      show a+(b+c) = a+b+c by omega]
    push_cast
    field_simp
    linear_combination (b.choose k : ℝ) * (c.choose k : ℝ) * he
  exact ne_of_gt (by exact_mod_cast Nat.choose_pos (by omega))

end
end B26
