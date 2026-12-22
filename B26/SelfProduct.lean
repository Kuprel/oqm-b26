import B26.Dual
import B26.ThreeForm

/-! A sharper bound for the exterior square of a four-form. Its
three-form derivative wedges to zero with itself, so we can first
remove the occupied component in the other factor. -/
namespace B26.Fock
open Finset
open scoped ComplexConjugate
noncomputable section
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

lemma empty_component (e : ι → ℂ) (he : ∑ i, ‖e i‖^2 = 1) (z : State ι) :
    sq ((-1:ℝ) • create e (annihilate e z) + z) = sq z - sq (annihilate e z) := by
  have hz : annihilate e (annihilate e z) = 0 := by
    have h := ann_anti_c e e z
    rw [neg_one_smul,← add_eq_zero_iff_eq_neg] at h
    funext t; exact add_self_eq_zero.mp (congrFun h t)
  have h := car_c e (annihilate e z)
  rw [hz,show create e (0:State ι) = 0 by simp [create,show ∀ i : ι,
    cre i (0:State ι) = 0 by intro i; funext s; simp [cre]],add_zero,he,one_smul] at h
  rw [sq_expand,sq,adj_c,h,adj_c]
  unfold sq; ring

lemma square_cut {z : State ι} (hz : Degree 4 z) (U : Frame ι) (i : ι) :
    U.cut i (wedge z z) = (2:ℝ) • wedge (U.cut i z) z := by
  rw [Frame.cut,annihilate_wedge hz,
    wedge_swap hz (show Degree 3 (annihilate (U.vec i) z) from U.deg hz i)]
  norm_num [two_smul,Frame.cut]

lemma square_term {z : State ι} (hz : Degree 4 z) (U : Frame ι) (i : ι) :
    wedge (U.cut i z) ((-1:ℝ) • create (U.vec i) (U.cut i z) + z) =
      wedge (U.cut i z) z := by
  have h : Degree 3 (U.cut i z) := U.deg hz i
  have hh : wedge (U.cut i z) (create (U.vec i) (U.cut i z)) = 0 := by
    simp only [create,wedge_rsum,wedge_cr,cre_wedge_r h,wedge_vanish h]
    simp [show ∀ k : ι, cre k (0:State ι) = 0 by intro k; funext t; simp [cre]]
  rw [wedge_ar,wedge_singleR,hh,smul_zero,zero_add]

theorem square_purity {z : State ι} (hz : Degree 4 z) (sz : sq z = 1)
    (U : Frame ι) {F : ℝ} (hf : Bound ι 3 4 F) :
    2 * sq (wedge z z) ≤ F * (4 - ∑ i, sq (U.cut i z)^2) := by
  have ht (i : ι) : sq (U.cut i (wedge z z)) ≤
      4*F*(sq (U.cut i z) - sq (U.cut i z)^2) := by
    have hd : Degree 4 ((-1:ℝ) • create (U.vec i) (U.cut i z) + z) := by
      intro s hs
      simp only [Pi.add_apply,Pi.smul_apply,Frame.cut,occ_degree hz _ s hs,hz s hs,
        smul_zero,add_zero]
    have h := hf _ _ (U.deg hz i) hd
    rw [square_term hz U i,Frame.cut,empty_component _ (U.unit i),sz] at h
    rw [square_cut hz,sq_scale,Frame.cut]
    linear_combination 4*h
  have e := sum_le_sum (s:=univ) (fun i _ => ht i)
  rw [U.trace_sq (wedge_deg hz hz),← mul_sum,sum_sub_distrib,U.trace_sq hz,sz] at e
  push_cast at e
  linear_combination e/4

end
end B26.Fock
