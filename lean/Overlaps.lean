import Overlap
import Coupled

/-!
# Overlaps, contraction energies and particle-hole exchange

These identities express the two comparison slacks by the overlaps of
the marginals, and read the overlaps after one form is complemented.
-/
namespace B26.Color.Ladder
open Finset B26.Fock
open scoped ComplexConjugate
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι]
variable {p q r k : ℕ} {x y : State ι}

/-- The energy after one deletion counts each k-body overlap q-k times. -/
theorem deletion_energy (hy : Degree (q+1) y) (x : State ι) :
    ∑ i, Fock.sq (wedge (ann i y) x) =
      ∑ k ∈ range (q+1), (-1:ℝ)^k * ((q+1:ℕ)-(k:ℝ)) * traceMoment (q+1) k y x := by
  simp_rw [fun i => alternating_all (ann_deg hy i) x]
  rw [sum_comm, ← sum_range_reflect (fun k =>
    (-1:ℝ)^k * ((q+1:ℕ)-(k:ℝ)) * traceMoment (q+1) k y x)]
  refine sum_congr rfl fun l hl => ?_
  have h := mem_range_succ_iff.mp hl
  rw [← mul_sum, ← ordered, Nat.add_sub_cancel, traceMoment,
    show q+1-(q-l) = l+1 by omega, Nat.factorial_succ, Nat.cast_sub h]
  push_cast
  field_simp
  ring

lemma overlap_trace (x y : State ι) : cutOverlap x y = traceMoment (q+1) q y x := by
  rw [traceMoment, Nat.add_sub_cancel_left, ordered_one, Nat.factorial_one, Nat.cast_one, div_one]

lemma ordered_holes (hy : Degree q y) (hx : Degree p x) (hd : Fintype.card ι = p+r)
    (l : ℕ) (hl : l ≤ q) :
    ordered l y y (holes x) (holes x) =
      ∑ j ∈ range (q-l+1), (-1:ℝ)^(q-l-j) / (j.factorial:ℝ) * ordered (l+j) y y x x := by
  induction l generalizing q y with
  | zero =>
    rw [ordered_diag, cut_holes hx, holes_sq, swap_energy hx hy, alternating_all hy]
    simp
  | succ l ih =>
    obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show q ≠ 0 by omega)
    rw [ordered]
    simp_rw [fun i => ih (ann_deg hy i) (show l ≤ q by omega)]
    rw [sum_comm, Nat.succ_sub_succ_eq_sub]
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_sum, show l+1+j = (l+j)+1 by omega, ordered]

/-- Overlaps with the complement of the second form. -/
theorem trace_holes (hy : Degree q y) (hx : Degree p x) (hd : Fintype.card ι = p+r)
    (hk : k ≤ q) :
    traceMoment q k y (holes x) =
      ∑ m ∈ range (k+1), (-1:ℝ)^m * (q-m).choose (k-m) * traceMoment q m y x := by
  rw [traceMoment, ordered_holes hy hx hd _ (Nat.sub_le ..), Nat.sub_sub_self hk, sum_div,
    ← sum_range_reflect (fun m => (-1:ℝ)^m * (q-m).choose (k-m) * traceMoment q m y x)]
  refine sum_congr rfl fun j hj => ?_
  have h := mem_range_succ_iff.mp hj
  have hc := Nat.choose_mul_factorial_mul_factorial (show j ≤ q-k+j by omega)
  rw [Nat.add_sub_cancel] at hc
  rw [Nat.add_sub_cancel, traceMoment, show q-(k-j) = q-k+j by omega, Nat.sub_sub_self h, ← hc]
  have hn : ((q-k+j).choose j : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega)).ne'
  push_cast
  field_simp

lemma cut_swap (x y : State ι) (a b : Finset ι) (n : ℕ)
    (h : ∀ c : Finset ι, c.card ≠ n → x (a ∪ c) = 0 ∨ ¬ Disjoint a c) :
    rightCut (cut x a) y b = (-1:ℂ)^(a.card*n + b.card*n) * conj (rightCut (cut y b) x a) := by
  simp only [rightCut, map_sum, mul_sum, map_mul, Complex.conj_conj]
  refine sum_congr rfl fun c _ => ?_
  by_cases ha : Disjoint a c
  swap
  · have h' : ¬ Disjoint c a := fun h' => ha h'.symm
    simp [cut, ha, h']
  by_cases hb : Disjoint b c
  swap
  · have h' : ¬ Disjoint c b := fun h' => hb h'.symm
    simp [cut, hb, h']
  by_cases hc : c.card = n
  swap
  · rcases h c hc with h|h
    · simp [cut, h, union_comm c a]
    · exact absurd ha h
  have sh {a c : Finset ι} (h : Disjoint a c) : sign a c = (-1:ℂ)^(a.card*c.card) * sign c a := by
    have s1 : shared a c = 1 := prod_eq_one fun i hi => if_neg (disjoint_left.mp h hi)
    have e := sign_swap a c
    rw [s1, mul_one] at e
    rw [← e, mul_assoc, sign_sq, mul_one]
  rw [cut, cut, cut, cut, if_pos ha, if_pos hb.symm, if_pos hb, if_pos ha.symm, union_comm c a,
    union_comm c b, sh ha, sh hb, hc, pow_add]
  have t (m : ℕ) : ((-1:ℂ)^m) * ((-1:ℂ)^m) = 1 := by rw [← mul_pow]; simp
  simp only [map_mul, conj_sign, map_pow, map_neg, map_one]
  linear_combination (-(-1:ℂ)^(a.card*n) * sign c a * conj (x (a ∪ c)) * sign c b * y (b ∪ c)) *
    t (b.card*n)

/-- The overlap is symmetric in the two forms. -/
theorem trace_symm (hx : Degree p x) (hy : Degree q y) (hp : k ≤ p) (hq : k ≤ q) :
    traceMoment p k x y = traceMoment q k y x := by
  rw [traceMoment, traceMoment, ordered_sets, ordered_sets,
    mul_div_cancel_left₀ _ (by positivity), mul_div_cancel_left₀ _ (by positivity)]
  have full {p q : ℕ} {x y : State ι} (hx : Degree p x) (hy : Degree q y) (hp : k ≤ p) (hq : k ≤ q) :
      (∑ a : Finset ι with a.card = p-k, Fock.sq (rightCut (cut x a) y)) =
      ∑ a : Finset ι with a.card = p-k, ∑ b : Finset ι with b.card = q-k,
        ‖rightCut (cut x a) y b‖^2 := by
    refine sum_congr rfl fun a ha => ?_
    rw [sq_eq, sum_filter]
    refine sum_congr rfl fun b _ => ?_
    split
    · rfl
    next hb =>
      have hu := cut_degree hx a
      rw [(mem_filter.mp ha).2, Nat.sub_sub_self hp] at hu
      have hz := rightCut_degree (p := k) (q := q-k) hu
        (show Degree (k+(q-k)) y by rwa [Nat.add_sub_cancel' hq]) b hb
      rw [hz, norm_zero, zero_pow two_ne_zero]
  rw [full hx hy hp hq, full hy hx hq hp, sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a ha => ?_
  rw [cut_swap x y a b k]
  · simp
  · intro c hc
    by_cases h : Disjoint a c
    · left
      apply hx
      rw [card_union_of_disjoint h, (mem_filter.mp ha).2]
      omega
    · exact Or.inr h

end
end B26.Color.Ladder
