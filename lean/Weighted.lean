import ThreeReal
import View
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! A contraction estimate that keeps the one-body weights. The two inputs
are scaled in opposite directions in the determinant basis. Each contraction
is then scaled by one factor per determinant, so an identity for all pairs
can be differentiated at a maximum. -/
namespace B26.Color.ThreeSharp
open Finset B26.Fock
open scoped ComplexConjugate
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι]
variable {p : ℕ} {x y : State ι} {μ : ι → ℝ}

def mass (μ : ι → ℝ) (s : Finset ι) := ∑ i ∈ s, μ i

def tilt (μ : ι → ℝ) (t : ℝ) (x : State ι) : State ι :=
  fun s => (Real.exp (t * mass μ s) : ℂ) * x s

omit [LinearOrder ι] [Fintype ι] in
lemma tilt_deg (hx : Degree p x) (t : ℝ) : Degree p (tilt μ t x) := by
  intro s hs
  simp [tilt,hx s hs]

omit [LinearOrder ι] [Fintype ι] in
lemma tilt_zero (x : State ι) : tilt μ 0 x = x := by
  funext s
  simp [tilt]

omit [Fintype ι] in
lemma ann_tilt (t : ℝ) (i : ι) (x : State ι) :
    ann i (tilt μ t x) = Real.exp (t * μ i) • tilt μ t (ann i x) := by
  funext s
  by_cases h : i ∈ s
  · simp [ann,tilt,h]
  · simp only [ann,tilt,h,if_false,Pi.smul_apply,Complex.real_smul,mass,sum_insert h,mul_add,
      Real.exp_add,Complex.ofReal_mul]
    ring

omit [Fintype ι] in
lemma cre_tilt (t : ℝ) (i : ι) (x : State ι) :
    cre i (tilt μ t x) = Real.exp (-(t * μ i)) • tilt μ t (cre i x) := by
  funext s
  by_cases h : i ∈ s
  · have e : t * mass μ (s.erase i) = -(t * μ i) + t * mass μ s := by
      unfold mass
      rw [← add_sum_erase s μ h]
      ring
    simp only [cre,tilt,h,if_true,Pi.smul_apply,Complex.real_smul,e,Real.exp_add,
      Complex.ofReal_mul]
    ring
  · simp [cre,tilt,h]

lemma cut_tilt (t : ℝ) (v z : State ι) :
    rightCut (tilt μ (-t) v) (tilt μ t z) = tilt μ t (rightCut v z) := by
  funext b
  simp only [rightCut,tilt,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  unfold cut
  by_cases h : Disjoint a b
  · have e : mass μ (a ∪ b) = mass μ a + mass μ b := sum_union h
    simp only [if_pos h,tilt,e,mul_add,Real.exp_add,neg_mul,Real.exp_neg]
    have ne : (Real.exp (t * mass μ a) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.exp_pos _).ne'
    simp only [map_mul,map_inv₀,Complex.conj_ofReal,Complex.ofReal_mul,Complex.ofReal_inv]
    field_simp
  · simp [h]

lemma scaleCut (a : ℝ) (v z : State ι) : rightCut (a • v) z = a • rightCut v z := by
  funext b
  simp only [rightCut,Pi.smul_apply,Complex.real_smul,map_mul,Complex.conj_ofReal,mul_sum,
    mul_assoc]

/-- The one-body mean with the given weights. -/
def mean (μ : ι → ℝ) (x : State ι) : ℝ := ∑ s, mass μ s * ‖x s‖^2

lemma mean_ann (μ : ι → ℝ) (x : State ι) : mean μ x = ∑ i, μ i * Fock.sq (ann i x) := by
  have h (i : ι) : Fock.sq (ann i x) = ∑ s, if i ∈ s then ‖x s‖^2 else 0 := by
    have e : Fock.sq (ann i x) = ip (cre i (ann i x)) x := (adjoint i _ _).symm
    rw [e,ip]
    refine sum_congr rfl fun s _ => ?_
    rw [Fock.occ]
    split
    · rw [Complex.sq_norm,Complex.normSq_apply]
      simp [Complex.mul_re]
    · simp
  simp only [mean,mass,h,mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [← sum_subset (subset_univ s) (fun i _ hi => by simp [hi])]
  exact sum_congr rfl fun i hi => by simp [hi]

omit [LinearOrder ι] in
lemma mean_nn (h : ∀ i, 0 ≤ μ i) (x : State ι) : 0 ≤ mean μ x :=
  sum_nonneg fun _ _ => mul_nonneg (sum_nonneg fun i _ => h i) (sq_nonneg _)

omit [LinearOrder ι] in
lemma mean_le {B : ℝ} (h : ∀ i, 0 ≤ μ i) (hs : ∑ i, μ i ≤ B) (x : State ι) :
    mean μ x ≤ B * Fock.sq x := by
  rw [sq_eq,mul_sum]
  exact sum_le_sum fun s _ => mul_le_mul_of_nonneg_right
    ((sum_le_sum_of_subset_of_nonneg (subset_univ s) fun i _ _ => h i).trans hs) (sq_nonneg _)

omit [LinearOrder ι] in
lemma tilt_energy (a t : ℝ) (x : State ι) :
    Fock.sq (Real.exp (t*a) • tilt μ t x) =
      ∑ s, Real.exp (t*(2*(a+mass μ s))) * ‖x s‖^2 := by
  rw [sq_eq]
  refine sum_congr rfl fun s _ => ?_
  simp only [Pi.smul_apply,tilt,Complex.real_smul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    Real.abs_exp,mul_pow]
  rw [← mul_assoc,← mul_pow,← Real.exp_add,← Real.exp_nat_mul]
  congr 2
  push_cast
  ring

omit [LinearOrder ι] in
lemma tilt_deriv (a : ℝ) (x : State ι) :
    HasDerivAt (fun t => Fock.sq (Real.exp (t*a) • tilt μ t x))
      (2*(a*Fock.sq x + mean μ x)) 0 := by
  simp only [tilt_energy]
  have h (s : Finset ι) : HasDerivAt (fun t : ℝ => Real.exp (t*(2*(a+mass μ s))) * ‖x s‖^2)
      (2*(a+mass μ s)*‖x s‖^2) 0 := by
    have e := ((hasDerivAt_mul_const (x:=(0:ℝ)) (2*(a+mass μ s))).exp).mul_const (‖x s‖^2)
    simpa using e
  have g := HasDerivAt.fun_sum (u:=univ) fun s _ => h s
  refine g.congr_deriv ?_
  rw [sq_eq,mean,mul_sum,← sum_add_distrib,mul_sum]
  exact sum_congr rfl fun s _ => by ring

/-- The part of the double contraction not explained by single contractions. -/
def residue (w : ℝ) (y x : State ι) (i j : ι) : State ι :=
  w⁻¹ • ((-1:ℝ) • cre i (rightCut (ann j y) x) + cre j (rightCut (ann i y) x)) +
    rightCut (ann j (ann i y)) x

lemma residue_sum (hy : Degree 3 y) (hx : Degree p x) (hp : 2 ≤ p) (hz : rightCut y x = 0)
    {w : ℝ} (hw : 2*w = (Fintype.card ι:ℝ)-p+1) (hw0 : 0 < w) :
    ∑ i, ∑ j, Fock.sq (residue w y x i j) =
      2*(firstMoment y x - 2/w*cutOverlap x y) := by
  let U (i : ι) := rightCut (ann i y) x
  have hu (i : ι) : Degree (p-2) (U i) :=
    rightCut_degree (ann_deg hy i) (by rw [Nat.add_sub_of_le hp]; exact hx)
  have h0 (u : State ι) : ∑ i, ip u (ann i (U i)) = 0 := by
    unfold U
    rw [cut_pull hy (by decide),hz]
    simp [ip]
  have ww := double_cre (p-2) U hu h0
  have wv := double_join hy (by decide) (by decide) x
  have vv : ∑ i, ∑ j, Fock.sq (rightCut (ann j (ann i y)) x) = 2*firstMoment y x := by
    simp only [firstMoment,ordered,← cut_adjoint,Fock.sq]
    ring
  rw [Nat.cast_sub hp] at ww
  have ex (i j : ι) : Fock.sq (residue w y x i j) =
      Fock.sq ((-1:ℝ) • cre i (U j) + cre j (U i)) * w⁻¹^2 +
      (2*ip ((-1:ℝ) • cre i (U j) + cre j (U i)) (rightCut (ann j (ann i y)) x))*w⁻¹ +
      Fock.sq (rightCut (ann j (ann i y)) x) := sq_expand _ _ _
  simp only [ex,sum_add_distrib,← sum_mul,← mul_sum]
  rw [ww,wv,vv]
  have e : (Fintype.card ι:ℝ)-((p:ℝ)-(2:ℕ))-1 = 2*w := by rw [hw]; push_cast; ring
  rw [e]
  unfold cutOverlap U
  push_cast
  field_simp
  ring

lemma residue_tilt (w t : ℝ) (y x : State ι) (i j : ι) :
    residue w (tilt μ (-t) y) (tilt μ t x) i j =
      Real.exp (t*(-(μ i+μ j))) • tilt μ t (residue w y x i j) := by
  have scre (i : ι) (a : ℝ) (z : State ι) : cre i (a • z) = a • cre i z := by
    rw [← Complex.coe_smul,cre_scale,Complex.coe_smul]
  have sann (i : ι) (a : ℝ) (z : State ι) : ann i (a • z) = a • ann i z := by
    rw [← Complex.coe_smul,ann_scale,Complex.coe_smul]
  have e1 : Real.exp (-t*μ j) * Real.exp (-(t*μ i)) = Real.exp (t*(-(μ i+μ j))) := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (-t*μ i) * Real.exp (-(t*μ j)) = Real.exp (t*(-(μ i+μ j))) := by
    rw [← Real.exp_add]; congr 1; ring
  have e3 : Real.exp (-t*μ i) * Real.exp (-t*μ j) = Real.exp (t*(-(μ i+μ j))) := by
    rw [← Real.exp_add]; congr 1; ring
  have ta (u v : State ι) : tilt μ t (u+v) = tilt μ t u + tilt μ t v := by
    funext s; simp [tilt,mul_add]
  have ts (a : ℝ) (u : State ι) : tilt μ t (a • u) = a • tilt μ t u := by
    funext s; simp only [tilt,Pi.smul_apply,Complex.real_smul]; ring
  simp only [residue,ann_tilt,sann,scaleCut,cut_tilt,scre,cre_tilt,ta,ts,smul_smul,smul_add,
    e1,e2,e3]
  congr 2
  · congr 1
    ring
  · congr 1
    ring

theorem weighted (h : Maximizes 3 p y x) (hf : 0 < Fock.sq (wedge y x)) (hp : 2 ≤ p)
    (hμ : ∀ i, 0 ≤ μ i) (hs : ∑ i, μ i = 3)
    {w : ℝ} (hw : 2*w = (Fintype.card ι:ℝ)-p+1) (hw0 : 0 < w) :
    (1-2/w)*(∑ i, mean μ (rightCut (ann i y) x) - ∑ i, μ i*Fock.sq (rightCut (ann i y) x)) +
      (Fock.sq (wedge y x)-1)*(mean μ y - mean μ x) ≤
      3*(firstMoment y x - 2/w*cutOverlap x y) := by
  let F := Fock.sq (wedge y x)
  let U (i : ι) := rightCut (ann i y) x
  have hz := h.orthogonal hf (by decide)
  let a (t : ℝ) := Fock.sq (Real.exp (t*0) • tilt (-μ) t y)
  let b (t : ℝ) := Fock.sq (Real.exp (t*0) • tilt μ t x)
  let r (i j : ι) (t : ℝ) := Fock.sq (Real.exp (t*(-(μ i+μ j))) • tilt μ t (residue w y x i j))
  let u (i : ι) (t : ℝ) := Fock.sq (Real.exp (t*(-μ i)) • tilt μ t (U i))
  let g (t : ℝ) := (F-1)*(a t*b t) + (∑ i, ∑ j, r i j t)/2 - (1-2/w)*∑ i, u i t
  have flip (t : ℝ) (z : State ι) : tilt (-μ) t z = tilt μ (-t) z := by
    funext s; simp [tilt,mass]
  have ea (t : ℝ) : a t = Fock.sq (tilt μ (-t) y) := by simp [a,flip]
  have eb (t : ℝ) : b t = Fock.sq (tilt μ t x) := by simp [b]
  have cutu (t : ℝ) (i : ι) : rightCut (ann i (tilt μ (-t) y)) (tilt μ t x) =
      Real.exp (t*(-μ i)) • tilt μ t (U i) := by
    rw [ann_tilt,scaleCut,cut_tilt]
    congr 2
    ring
  have key (t : ℝ) : Fock.sq (wedge (tilt μ (-t) y) (tilt μ t x)) =
      a t*b t - (∑ i, ∑ j, r i j t)/2 + (1-2/w)*∑ i, u i t := by
    have z : rightCut (tilt μ (-t) y) (tilt μ t x) = 0 := by
      rw [cut_tilt,hz]; funext s; simp [tilt]
    have o := three_order (tilt_deg h.dx (-t) (μ:=μ)) (tilt μ t x)
    have s := residue_sum (tilt_deg h.dx (-t) (μ:=μ)) (tilt_deg h.dy t (μ:=μ)) hp z hw hw0
    have ov : cutOverlap (tilt μ t x) (tilt μ (-t) y) = ∑ i, u i t :=
      sum_congr rfl fun i _ => congrArg Fock.sq (cutu t i)
    simp only [residue_tilt] at s
    rw [z,(sq_zero_iff _).mpr rfl,ov,← firstMoment,← ea,← eb] at o
    rw [ov] at s
    change ∑ i, ∑ j, r i j t = _ at s
    rw [o,s]
    ring
  have pos (t : ℝ) : 0 ≤ g t := by
    have m := h.bound _ _ (tilt_deg h.dx (-t) (μ:=μ)) (tilt_deg h.dy t (μ:=μ))
    rw [key,← ea,← eb] at m
    change _ ≤ F*a t*b t at m
    unfold g
    linarith only [m]
  have zero : g 0 = 0 := by
    have k := key 0
    rw [neg_zero,tilt_zero,tilt_zero] at k
    have a0 : a 0 = 1 := by rw [ea,neg_zero,tilt_zero,h.nx]
    have b0 : b 0 = 1 := by rw [eb,tilt_zero,h.ny]
    unfold g
    rw [a0,b0] at k ⊢
    change F = _ at k
    linarith only [k]
  have hmin : IsLocalMin g 0 := Filter.Eventually.of_forall fun t => by rw [zero]; exact pos t
  have da : HasDerivAt a (2*(0*Fock.sq y + mean (-μ) y)) 0 := tilt_deriv 0 y
  have db : HasDerivAt b (2*(0*Fock.sq x + mean μ x)) 0 := tilt_deriv 0 x
  have dr : HasDerivAt (fun t => ∑ i, ∑ j, r i j t)
      (∑ i, ∑ j, 2*(-(μ i+μ j)*Fock.sq (residue w y x i j) + mean μ (residue w y x i j))) 0 :=
    HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => tilt_deriv _ _
  have du : HasDerivAt (fun t => ∑ i, u i t)
      (∑ i, 2*(-μ i*Fock.sq (U i) + mean μ (U i))) 0 :=
    HasDerivAt.fun_sum fun i _ => tilt_deriv _ _
  have dg := (((da.mul db).const_mul (F-1)).add (dr.div_const 2)).sub (du.const_mul (1-2/w))
  have e := hmin.hasDerivAt_eq_zero dg
  have a0 : a 0 = 1 := by rw [ea,neg_zero,tilt_zero,h.nx]
  have b0 : b 0 = 1 := by rw [eb,tilt_zero,h.ny]
  have neg : mean (-μ) y = -mean μ y := by
    simp [mean,mass]
  rw [a0,b0,neg] at e
  have bound : ∑ i, ∑ j, 2*(-(μ i+μ j)*Fock.sq (residue w y x i j) +
      mean μ (residue w y x i j)) ≤ 6*∑ i, ∑ j, Fock.sq (residue w y x i j) := by
    simp only [mul_sum]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    have m := mean_le hμ hs.le (residue w y x i j)
    linarith only [m,mul_nonneg (add_nonneg (hμ i) (hμ j)) (sq_nn (residue w y x i j))]
  rw [residue_sum h.dx h.dy hp hz hw hw0] at bound
  simp only [← mul_sum,sum_add_distrib,neg_mul,sum_neg_distrib] at e bound
  change (1-2/w)*(∑ i, mean μ (U i) - ∑ i, μ i*Fock.sq (U i)) + (F-1)*_ ≤ _
  linarith only [e,bound]

end
end B26.Color.ThreeSharp
