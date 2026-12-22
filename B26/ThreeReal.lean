import B26.NoThree

/-!
# The three-form estimate with real half-degrees

There is a direct induction with no comparisons to five-forms. One
contraction estimate is used on each side of the three-form. This gives
the predicted constant when both other degrees are even and a uniform
finite-size bound when one is odd.
-/
namespace B26.Color
open Finset B26.Fock
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι]
variable {p r : ℕ} {x y : State ι}

theorem Maximizes.three_energy (h : Maximizes 3 p y x) (hf : 0 < Fock.sq (wedge y x)) :
    cutOverlap x y = Fock.sq (wedge y x) - 1 + firstMoment y x := by
  have e := three_order h.dx x
  rw [h.orthogonal hf (by decide),h.nx,h.ny,(sq_zero_iff _).mpr rfl] at e
  unfold firstMoment
  linarith only [e]

theorem Maximizes.first_gain (h : Maximizes 3 p y x) (hd : Fintype.card ι = 3+p+r)
    (hf : 0 < Fock.sq (wedge y x)) (hp : 2 ≤ p) :
    2 * (Fock.sq (wedge y x)-1) ≤ ((r:ℝ)/2) * firstMoment y x := by
  have e := first_two h.dx h.dy (by decide) hp hd (h.orthogonal hf (by decide))
  rw [h.three_energy hf,firstMoment] at e
  push_cast at e
  unfold firstMoment
  linarith only [e]

/-- The first moments on the two other states add to the three-form's
self energy. -/
theorem Maximizes.split_three (h : Maximizes 3 (p+1) y x)
    (hf : 0 < Fock.sq (wedge y x)) :
    selfEnergy y = firstMoment y x + firstMoment y (third x y) := by
  have hq : 0 < Fock.sq (wedge x y) := by rwa [h.swapped_sq]
  have single (u : State ι) (hu : Degree 1 u) :
      Fock.sq (rightCut u y) + Fock.sq (rightCut u x) +
        Fock.sq (rightCut u (third x y)) = Fock.sq u := by
    rw [third,rightCut_scale,sq_scale,cut_holes (wedge_deg h.dy h.dx),holes_sq,
      swap_energy (wedge_deg h.dy h.dx) hu,single_order hu,h.swap.single hu,
      inv_pow,Real.sq_sqrt hq.le]
    field_simp
    ring
  have e := sum_congr (s₁:=univ) rfl fun i _ =>
    sum_congr (s₁:=univ) rfl fun j _ => single _ (ann_deg (ann_deg h.dx i) j)
  simp only [sum_add_distrib] at e
  have tr : (∑ i, ∑ j, Fock.sq (ann j (ann i y))) = 6 := by
    simp_rw [fun i => ann_trace (ann_deg h.dx i),← mul_sum,ann_trace h.dx,h.nx]
    norm_num
  rw [tr] at e
  rw [self_three h.dx h.nx]
  simp only [firstMoment,ordered,← cut_adjoint,← show ∀ u : State ι,
    Fock.sq u = ip u u from fun _ => rfl]
  linarith only [e]

lemma gain_both {b c F X Z : ℝ} (hb : 0 < b) (hc : 0 ≤ c)
    (hx : 2*(F-1) ≤ c*X) (hz : 2*(F-1) ≤ b*Z)
    (ht : (b+1)*(c+1)*c^2*(F-1+X) ≤ b*(c+2)*((c+1)^2*(2+F-Z)-(4*c+3)*F)) :
    F ≤ (b+1)*(c+1)/(b+c+1) := by
  apply (le_div_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_left _ (show 0 < (3*c+2)*(c+2) by positivity)
  linear_combination (b+1)*(c+1)*c*hx + (c+2)*(c+1)^2*hz + ht

/-- The exact step when a bound at the preceding three-particle
cut is available. The parameter b measures the gain in the rotated
first-moment inequality. -/
theorem Maximizes.three_both (h : Maximizes 3 (p+1) y x)
    (hd : Fintype.card ι = 3+(p+1)+r) (hp : 2 ≤ p+1)
    (hf : 0 < Fock.sq (wedge y x))
    {b c : ℝ} (hb : 0 < b) (hc : (r:ℝ) = 2*c)
    (hz : 2*(Fock.sq (wedge y x)-1) ≤ b * firstMoment y (third x y))
    (prev : Bound ι 3 (p+1-2) (b*(c+2)/(b+c+1))) :
    Fock.sq (wedge y x) ≤ (b+1)*(c+1)/(b+c+1) := by
  have hcn : 0 ≤ c := by linarith only [hc,Nat.cast_nonneg (α:=ℝ) r]
  have hx := h.first_gain hd hf hp
  rw [hc,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hx
  by_contra! gt
  let F := Fock.sq (wedge y x)
  let E := b*(c+2)*F/((b+1)*(c+1))
  have eg : b*(c+2)/(b+c+1) ≤ E := by
    unfold E F
    have a := mul_le_mul_of_nonneg_left gt.le (show 0 ≤ b*(c+2) by positivity)
    field_simp at a ⊢
    linarith only [a]
  have curr : Bound ι 3 (p+1-2) E := by
    intro u v hu hv
    exact (prev u v hu hv).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right eg (sq_nn _)) (sq_nn _))
  have coeff : (b+1)*(c+1)*E = b*(c+2)*F := by
    unfold E
    field_simp
  have ht := h.centered_transfer hd hf (by decide)
    (le_trans (by positivity) eg) curr hp (F/(c+1))
  rw [h.mixed,h.split_three hf,h.three_energy hf] at ht
  push_cast at ht
  rw [hc] at ht
  apply (not_le_of_gt gt)
  apply gain_both hb hcn hx hz
  have cg := center_scalar (S:=firstMoment y x + firstMoment y (third x y))
    (T:=F-1+firstMoment y x) hb hcn hf coeff
  unfold F at *
  have e := cg (by linarith only [ht])
  linarith only [e]

lemma three_endpoint (hd : Fintype.card ι = 3+p+r) (hs : p ≤ 1 ∨ r ≤ 1)
    {B : ℝ} (hB : 1 ≤ B) : Bound ι 3 p B := by
  have base (i k : ℕ) (hi : i ≤ 1) : Bound ι k i 1 := by
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · exact (empty_bound k).swap
    · exact (pauli k).swap
  have ht : Bound ι 3 p 1 := by
    rcases hs with a|a
    · exact base p 3 a
    · exact (base r p a).cycle hd zero_le_one
  intro u v hu hv
  exact (ht u v hu hv).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hB (sq_nn _)) (sq_nn _))

/-- In all dimensions, the Yang expression with real rather than
floored half-degrees bounds multiplication by a three-form. -/
theorem three_real (hd : Fintype.card ι = 3+p+r) :
    Bound ι 3 p (((p:ℝ)/2+1)*(r/2+1)/(p/2+r/2+1)) := by
  induction p using Nat.strong_induction_on generalizing r with
  | h p ih =>
    by_cases low : p ≤ 1 ∨ r ≤ 1
    · apply three_endpoint hd low
      apply (le_div_iff₀ (by positivity)).mpr
      linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) p) (Nat.cast_nonneg (α:=ℝ) r)]
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show p ≠ 0 by omega)
    have hp : 2 ≤ k+1 := by omega
    have prev := ih (k+1-2) (by omega) (r:=r+2) (by omega)
    rw [Nat.cast_sub hp] at prev
    push_cast at prev
    apply reduce_max (by positivity)
    intro y x hy hx ny nx hf hm
    let h : Maximizes 3 (k+1) y x := ⟨hy,hx,ny,nx,hm⟩
    have dh : Fintype.card ι = k+1+3+r := by omega
    have hq : 0 < Fock.sq (wedge x y) := by rwa [h.swapped_sq]
    have hz := (h.swap.rotate dh hq).first_gain (r:=k+1) (by omega)
      (by rwa [h.swap.third_sq dh]) (by omega)
    rw [h.swap.third_sq dh,h.swapped_sq] at hz
    apply h.three_both hd hp hf (by positivity) (by ring) hz
    convert prev using 1
    · omega
    · push_cast
      ring

/-- In odd dimension the three-form bound has the exact integer
arguments when both remaining degrees are even. -/
theorem three_even_even {b c : ℕ} (hd : Fintype.card ι = 3+2*b+2*c) :
    Triple ι 3 (2*b) (2*c) := by
  have ht := three_real hd
  rw [Triple,show 3/2=1 by decide,show 2*b/2=b by omega,show 2*c/2=c by omega,
    yang_single]
  push_cast at ht
  convert ht using 1
  ring

end
end B26.Color

namespace B26.Fock
open B26.Color
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι] {b c m n : ℕ}

/-- The additive error for the real half-degree bound in even dimension. -/
def threeGap (m n : ℕ) : ℝ :=
  ((m-n:ℕ):ℝ)*((m-n:ℕ)+1)/(((m:ℝ)-1)*(2*m-1))

lemma threeGap_lt (hn : 2 ≤ n) (hm : n ≤ m) : threeGap m n < 1/2 := by
  have h : (2:ℝ) ≤ m := by exact_mod_cast (hn.trans hm)
  have hu : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hv : (n:ℝ) ≤ m := by exact_mod_cast hm
  unfold threeGap
  rw [Nat.cast_sub hm]
  apply (div_lt_iff₀ (mul_pos (by linarith) (by linarith))).mpr
  nlinarith only [mul_nonneg (sub_nonneg.mpr hu)
    (show 0 ≤ 2*(m:ℝ)-n-1 by linarith),h]

/-- A uniform three-particle bound within half a unit of the attained
value in the trace-binomial convention. -/
theorem three_finite (hd : Fintype.card ι = 2*m) (hn : n ≤ m) (hk : 3 ≤ 2*n) :
    DensityBound ι (2*n) 3 (catalogue m n 3 + threeGap m n) := by
  let b := n-2
  let c := m-n
  have eb : n = b+2 := by unfold b; omega
  have ec : m = b+c+2 := by unfold c; omega
  have g : catalogue m n 3 + threeGap m n =
      (((2*b+1:ℕ):ℝ)/2+1)*(((2*c:ℕ):ℝ)/2+1)/
        (((2*b+1:ℕ):ℝ)/2+((2*c:ℕ):ℝ)/2+1) := by
    rw [← yang_catalogue hn hk,show 3/2=1 by decide,show (2*n-3)/2=b by omega,
      show m-n=c by omega,yang_single,threeGap,show m-n=c by omega,ec]
    push_cast
    rw [show (b:ℝ)+c+2-1=b+c+1 by ring,
      show 2*((b:ℝ)+c+2)-1=2*(b+c)+3 by ring]
    field_simp
    ring
  rw [g,show 2*n=3+(2*b+1) by omega]
  exact (density_iff (by positivity)).mpr (three_real (by omega))

end
end B26.Fock
