import B26.ThreeReal
import B26.EvenSquare

/-!
# Eight particles with an arbitrary number of orbitals

When the second input is a five-form the comparison with the rotated
pair has coefficient one, even when the number of holes is odd.
-/

namespace B26.Color
open Finset B26.Fock
noncomputable section
variable {ι : Type} [Fintype ι] [LinearOrder ι] {y x : State ι} {r : ℕ}

lemma Maximizes.five_transfer (h : Maximizes 3 5 y x)
    (hd : Fintype.card ι = 3+5+r) (hf : 0 < Fock.sq (wedge y x)) :
    cutOverlap x y ≤ selfEnergy y := by
  have hm : Bound ι 3 r (Fock.sq (wedge y x)) :=
    (h.bound.cycle (by omega) hf.le).swap
  have e := sum_le_sum (s:=univ) fun i _ =>
    h.local_cut hd hf (ann_deg h.dx i) (by decide) hf.le hm
  rw [← mul_sum,← mul_sum] at e
  exact le_of_mul_le_mul_left e hf

theorem three_five_real (hd : Fintype.card ι = 3+5+r) :
    Bound ι 3 5 (3*((r:ℝ)+2)/(r+6)) := by
  apply reduce_max (by positivity)
  intro y x hy hx ny nx hf hm
  let h : Maximizes 3 5 y x := ⟨hy,hx,ny,nx,hm⟩
  let c := (r:ℝ)/2
  have hc : 0 ≤ c := by unfold c; positivity
  have hcr : (r:ℝ)=2*c := by unfold c; ring
  let F := Fock.sq (wedge y x)
  have target : 3*((r:ℝ)+2)/(r+6) = (2+1)*(c+1)/(2+c+1) := by
    rw [hcr]
    field_simp
    ring
  rw [target]
  by_contra! gt
  let E := 2*(c+2)*F/((2+1)*(c+1))
  have ec : (2+1)*(c+1)*E = 2*(c+2)*F := by
    unfold E
    field_simp
  have eb : 2-4/((Fintype.card ι:ℝ)-2) ≤ E := by
    rw [hd]
    push_cast
    rw [hcr,show (8:ℝ)+2*c-2=2*(2+c+1) by ring]
    unfold E F
    have a := gt.le
    field_simp at a ⊢
    linear_combination 4*(c+2)*a
  have three : Bound ι 3 (5-2) E := by
    intro u v hu hv
    exact (three_wedge (by omega) u v hu hv).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right eb (sq_nn _)) (sq_nn _))
  have energy := h.three_energy hf
  have low : (c+2) * (F-1) ≤ c * cutOverlap x y := by
    have e := h.first_gain hd hf (by decide)
    unfold F c
    linear_combination e - ((r:ℝ)/2)*energy
  have same : 2*(2+c)*cutOverlap x y ≤ 2*(c+2)*selfEnergy y := by
    rw [add_comm c]
    exact mul_le_mul_of_nonneg_left (h.five_transfer hd hf) (by positivity)
  have center := h.centered_transfer hd hf (by decide)
    (show 0 ≤ E by unfold E F; positivity) three (by decide) (F/(c+1))
  rw [h.mixed,show 2-selfEnergy y+firstMoment y x+Fock.sq (wedge y x) =
      3-selfEnergy y+cutOverlap x y by linarith only [energy]] at center
  push_cast at center
  rw [hcr] at center
  exact (not_lt_of_ge (gain_scalar (by norm_num : (0:ℝ)<2) hc (by linarith)
    low same (center_scalar (by norm_num) hc hf ec center))) gt

/-- At an extremum, a nonzero contraction into degree three realizes
at least the indicated ratio. We retain products to avoid division by
a possibly zero residual. -/
theorem Maximizes.down_three (h : Maximizes 3 5 y x)
    (hd : Fintype.card ι = 3+5+r) (hr : 0 < r)
    {F : ℝ} (he : Fock.sq (wedge y x) = F) (hf : 1 < F) :
    ∃ v : State ι, Degree 3 v ∧ 0 < Fock.sq v ∧
      r*((r:ℝ)+4)*F*(F-1)*Fock.sq v ≤
        (3*((r:ℝ)+2)^2 - 4*(2*r+3)*F) * Fock.sq (wedge y v) := by
  have hp := zero_lt_one.trans hf
  have hf' := he.symm ▸ hp
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  let u : ℝ := 2*F/(r+2)
  have hu : (r+2:ℝ)*u=2*F := by unfold u; field_simp
  have hu' : (r+2:ℝ)*(F-u)=r*F := by linarith only [hu]
  have hpos : 0 < F-u := pos_of_mul_pos_right (hu' ▸ mul_pos hr' hp) (by positivity)
  have hg := h.first_gain hd hf' (by decide)
  have ht := h.three_energy hf'
  rw [he] at hg ht
  have low : ((r:ℝ)+4)*(F-1) ≤ r * cutOverlap x y := by
    linear_combination 2*hg - (r:ℝ)*ht
  have tpos : 0 < cutOverlap x y :=
    pos_of_mul_pos_right (lt_of_lt_of_le (mul_pos (by positivity) (sub_pos.mpr hf)) low) hr'.le
  let N (i : ι) := rightCut (ann i y) x
  let V (i : ι) := centered y x i u
  let D := 3*((r:ℝ)+2)^2 - 4*(2*r+3)*F
  have high : ((r:ℝ)+2)^2 * ∑ i, Fock.sq (V i) ≤ D * F := by
    unfold V D
    rw [h.centered_sum hd (by decide),h.mixed,he]
    push_cast
    have a : 2-selfEnergy y+firstMoment y x+F ≤ 3 := by
      linarith only [ht, h.five_transfer hd hf']
    have z := mul_le_mul_of_nonneg_left a
      (show 0 ≤ ((r:ℝ)+2)^2 by positivity)
    unfold u
    field_simp
    linarith only [z]
  have hd0 : 0 ≤ D := nonneg_of_mul_nonneg_left
    ((mul_nonneg (sq_nonneg _) (sum_nonneg fun i _ => sq_nn (V i))).trans high) hp
  have hc : (∑ i, (r:ℝ)*(r+4)*F*(F-1)*Fock.sq (V i)) ≤
      ∑ i, D*(F-u)^2*Fock.sq (N i) := by
    rw [← mul_sum, ← mul_sum]
    apply le_of_mul_le_mul_left _ (show 0 < ((r:ℝ)+2)^2 by positivity)
    have z := mul_le_mul_of_nonneg_left high
      (show 0 ≤ (r:ℝ)*(r+4)*F*(F-1) from
        mul_nonneg (by positivity) (sub_nonneg.mpr hf.le))
    have a := mul_le_mul_of_nonneg_left low (show 0 ≤ (r:ℝ)*D*F^2 by positivity)
    have e := congrArg (fun z : ℝ => z^2) hu'
    change _ ≤ ((r:ℝ)+2)^2*(D*(F-u)^2*cutOverlap x y)
    linear_combination z + a - D * cutOverlap x y * e
  have hv (i : ι) : Degree 3 (N i) := rightCut_degree (ann_deg h.dx i) h.dy
  have cs (i : ι) : ((F-u)*Fock.sq (N i))^2 ≤ Fock.sq (wedge y (N i))*Fock.sq (V i) := by
    have a := ip_sq (wedge y (N i)) (V i)
    unfold V at a
    rw [h.centered_inner hf' (by decide),he] at a
    exact a
  by_contra! bad
  apply (not_lt_of_ge hc)
  have row (i : ι) (hi : 0 < Fock.sq (N i)) :
      D*(F-u)^2*Fock.sq (N i) < (r:ℝ)*(r+4)*F*(F-1)*Fock.sq (V i) := by
    have hz : 0 < Fock.sq (V i) :=
      pos_of_mul_pos_right ((sq_pos_of_pos (mul_pos hpos hi)).trans_le (cs i)) (sq_nn _)
    have z := mul_lt_mul_of_pos_right (bad (N i) (hv i) hi) hz
    apply lt_of_mul_lt_mul_right _ hi.le
    unfold D at *
    linarith only [mul_le_mul_of_nonneg_left (cs i) hd0,z]
  apply sum_lt_sum
  · intro i _
    rcases (sq_nn (N i)).eq_or_lt with hi|hi
    · rw [← hi,mul_zero]
      exact mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hf.le)) (sq_nn _)
    exact (row i hi).le
  obtain ⟨i,hi⟩ : ∃ i, 0 < Fock.sq (N i) := by
    by_contra! hn
    exact (not_lt_of_ge (sum_nonpos (s:=univ) fun j _ => hn j)) tpos
  exact ⟨i,mem_univ i,row i hi⟩

/-- Equality for the three-versus-five bound away from the endpoint
requires equality in the six-particle bound with the same three-form. -/
theorem Maximizes.five_equality (h : Maximizes 3 5 y x)
    (hd : Fintype.card ι = 3+5+r) (hr : 0 < r)
    (he : Fock.sq (wedge y x) = 3*((r:ℝ)+2)/(r+6)) :
    ∃ v : State ι, Degree 3 v ∧ 0 < Fock.sq v ∧
      Fock.sq (wedge y v) = (2-4/((Fintype.card ι:ℝ)-2))*Fock.sq v := by
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have hgt : 1 < 3*((r:ℝ)+2)/(r+6) := by
    field_simp
    linarith
  obtain ⟨v,hv,hv0,hl⟩ := h.down_three hd hr he hgt
  refine ⟨v,hv,hv0,le_antisymm ?_ ?_⟩
  · simpa only [h.nx, mul_one] using three_wedge (ι:=ι) (by omega) y v h.dx hv
  rw [hd]
  push_cast
  rw [show (8:ℝ)+r-2=r+6 by ring]
  field_simp at hl ⊢
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hr')
  linarith only [hl]

theorem four_four_real (hd : Fintype.card ι = 4+4+r) :
    Bound ι 4 4 (6*((r:ℝ)+2)*(r+4)/((r+6)*(r+8))) := by
  have h := transfer (ι:=ι) (p:=3) (q:=4) (by omega) (by positivity)
    (three_five_real (r:=r) (by omega))
  rw [hd] at h
  push_cast at h
  convert h using 1
  field_simp
  ring

end
end B26.Color
