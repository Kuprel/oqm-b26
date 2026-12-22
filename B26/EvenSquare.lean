import B26.NoThree
/-! A sharp square bound using odd multiplication on every orbital contraction. -/
namespace B26.Color
open Finset B26.Fock
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι]
variable {p m : ℕ} {x y : State ι} {B : ℝ}

lemma odd_single_energy (hx : Degree p x) (hp : p % 2 = 1)
    (hy : Degree (p+1) y) (hb : 0 ≤ B) (hout : Bound ι p (p+1) B) :
    Fock.sq (wedge x y) ≤ B * (Fock.sq x * Fock.sq y - Fock.sq (rightCut x y)) := by
  let t := Fock.sq x
  rcases (sq_nn x).eq_or_lt with e|ht
  · have hz := Fock.sq_zero e.symm
    subst x
    simp [rightCut,wedge, Fock.sq,ip]
  let u := rightCut x y
  let v := wedge x u
  have hu : Degree 1 u := rightCut_degree hx hy
  have hv : Degree (p+1) v := wedge_deg hx hu
  have h0 := (Bound.swap (pauli (ι:=ι) p)) x u hx hu
  rw [one_mul] at h0
  have hvy : ip v y = Fock.sq u := (cut_adjoint x u y).symm
  let z := (-1 : ℝ) • v + t • y
  have hz : Degree (p+1) z := fun i hi => by simp [z,hv i hi,hy i hi]
  have he : Fock.sq z ≤ t^2 * Fock.sq y - t * Fock.sq u := by
    rw [show z = (-1:ℝ) • v + t • y from rfl, sq_expand, sq_scale,
      ip_comm v, ip_smul, ip_comm y, hvy]
    change Fock.sq v ≤ t * Fock.sq u at h0
    linarith only [h0]
  have hh := hout x z hx hz
  have hw : wedge x z = t • wedge x y := by
    have hv0 : wedge x v = 0 := odd_double hx hp u
    rw [show z = (-1:ℝ) • v + t • y from rfl,wedge_ar,wedge_singleR,hv0,
      smul_zero,zero_add,wedge_singleR]
  rw [hw,sq_scale] at hh
  have hf := hh.trans (mul_le_mul_of_nonneg_left he (mul_nonneg hb ht.le))
  apply le_of_mul_le_mul_left _ (pow_pos ht 2)
  change t^2 * _ ≤ B * t * (t^2 * _ - t * Fock.sq u) at hf
  change t^2 * _ ≤ t^2 * (B * (t * _ - Fock.sq u))
  linarith only [hf]

lemma even_square_row (hy : Degree (p+1) y) (hp : p % 2 = 1) (i : ι) :
    Fock.sq (ann i (wedge y y)) = 4 * Fock.sq (wedge (ann i y) y) := by
  have hev : Even (p+1) := Nat.even_iff.mpr (by omega)
  rw [ann_wedge hy,hev.neg_one_pow,one_smul,wedge_swap hy (ann_deg hy i),
    (hev.mul_right p).neg_one_pow,one_smul,← two_smul ℝ,sq_scale]
  norm_num

theorem even_square (hy : Degree (p+1) y) (hp : p % 2 = 1)
    (hb : 0 ≤ B) (hout : Bound ι p (p+1) B) :
    ((p:ℝ)+1) * Fock.sq (wedge y y) ≤
      2 * B * (((p:ℝ)+1) * Fock.sq y ^ 2 - cutOverlap y y) := by
  have e := sum_le_sum (s:=univ)
    (fun i _ => odd_single_energy (ann_deg hy i) hp hy hb hout)
  rw [← mul_sum,sum_sub_distrib,← sum_mul,ann_trace hy] at e
  have t := ann_trace (wedge_deg hy hy)
  simp only [even_square_row hy hp,← mul_sum] at t
  push_cast at t e
  unfold cutOverlap
  linarith only [t,e]

end
end B26.Color
