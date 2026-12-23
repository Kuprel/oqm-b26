import View
import Mixed

/-! Traces of products of one-body matrices as sums of contractions. -/
namespace B26.Color.ThreeSharp
open Finset B26.Fock
open scoped ComplexConjugate
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι]

/-- The given orbital basis. -/
def standard (ι : Type) [LinearOrder ι] [Fintype ι] : Frame ι :=
  Frame.ofComplete (fun i j => if i = j then 1 else 0) (by
    intro j k
    simp [apply_ite (fun z : ℂ => conj z),eq_comm])

lemma standard_cut (i : ι) (x : State ι) : (standard ι).cut i x = ann i x := by
  simp [standard,Frame.ofComplete,Frame.cut,annihilate,apply_ite (fun z : ℂ => conj z),ite_smul]

lemma contract_trace {κ : Type} (I : Finset κ) (v : κ → State ι) (hv : ∀ a, Degree 1 (v a))
    (t : State ι) : ((∑ a ∈ I, Fock.sq (rightCut (v a) t) : ℝ):ℂ) =
      ∑ k, ∑ l, innerC (ann k t) (ann l t) *
        ∑ a ∈ I, conj (ann l (v a) ∅) * ann k (v a) ∅ := by
  have e (a : κ) : (Fock.sq (rightCut (v a) t):ℂ) =
      ∑ k, ∑ l, innerC (ann k t) (ann l t) * (conj (ann l (v a) ∅) * ann k (v a) ∅) := by
    rw [← innerC_self,cut_single (hv a),annihilate]
    simp only [innerC_sum,innerC_sum',innerC_smul,innerC_smul',starRingEnd_self_apply,
      mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
  rw [Complex.ofReal_sum]
  simp only [e,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_comm

theorem overlap_trace {ω : State ι} (ho : Degree 2 ω) (t : State ι) :
    (cutOverlap t ω : ℂ) = tr t ω := by
  unfold cutOverlap
  rw [contract_trace _ _ (fun i => ann_deg ho i)]
  unfold tr
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  congr 1
  have h := (standard ι).trace_one (ann_deg ho l) (ann k ω)
  simp only [standard_cut] at h
  rw [← h]
  refine sum_congr rfl fun i _ => ?_
  rw [eq_neg_of_add_eq_zero_left (ann_anti l i ω),eq_neg_of_add_eq_zero_left (ann_anti k i ω)]
  simp

theorem moment_trace {y : State ι} (hy : Degree 3 y) (t : State ι) :
    (firstMoment y t : ℂ) = tr t y := by
  have e : 2*firstMoment y t = ∑ a ∈ (univ : Finset ι) ×ˢ (univ : Finset ι),
      Fock.sq (rightCut (ann a.2 (ann a.1 y)) t) := by
    rw [sum_product]
    simp only [firstMoment,ordered,← cut_adjoint,Fock.sq]
    ring
  have h := congrArg (fun r : ℝ => (r:ℂ)) e
  simp only [contract_trace _ _ (fun a : ι × ι => ann_deg (ann_deg hy a.1) a.2)] at h
  have c (k l : ι) : ∑ a ∈ (univ : Finset ι) ×ˢ (univ : Finset ι),
      conj (ann l (ann a.2 (ann a.1 y)) ∅) * ann k (ann a.2 (ann a.1 y)) ∅ =
      2*innerC (ann l y) (ann k y) := by
    have g := (standard ι).coord_one hy y l k
    simp only [Frame.coeff,Frame.triple,Frame.pair,standard_cut] at g
    rw [sum_product]
    exact g
  simp only [c] at h
  have k : ∑ k, ∑ l, innerC (ann k t) (ann l t)*(2*innerC (ann l y) (ann k y)) = 2*tr t y := by
    unfold tr
    simp only [mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [k] at h
  push_cast at h
  exact mul_left_cancel₀ (by norm_num) h

end
end B26.Color.ThreeSharp
