import B26.NoThree

/-!
Second variation at a maximizing pair. The calculation uses both signs
of a real perturbation, then a second perturbation with opposite phases.
-/
namespace B26.Color
open Finset B26.Fock
open scoped ComplexConjugate
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι]
variable {p q : ℕ} {x y u v : State ι}

lemma quadratic_le {a b c : ℝ} (h : ∀ t : ℝ, a*t^2 ≤ b*t^2+c*t^4) : a ≤ b := by
  by_contra! hn
  let d := (a-b)/(|c|+1)
  have hd : 0 < d := div_pos (sub_pos.mpr hn) (by positivity)
  have h₁ := h (Real.sqrt d)
  rw [show (4:ℕ) = 2*2 from rfl, pow_mul, Real.sq_sqrt hd.le] at h₁
  have h₂ : (|c|+1)*d = a-b := mul_div_cancel₀ _ (by positivity)
  have h₃ := mul_le_mul_of_nonneg_right (le_abs_self c) hd.le
  apply (not_lt_of_ge (le_of_mul_le_mul_right
    (show a*d ≤ (b+c*d)*d by linarith only [h₁]) hd))
  linarith only [h₂,h₃,hd]

lemma variation_line (h : Maximizes p q x y) (hu : Degree p u) (hv : Degree q v) (t : ℝ) :
    Fock.sq ((t^2) • wedge u v + (t • (wedge u y + wedge x v) + wedge x y)) ≤
      Fock.sq (wedge x y) * Fock.sq (t • u + x) * Fock.sq (t • v + y) := by
  have hx : Degree p (t • u + x) := fun s hs => by simp [hu s hs, h.dx s hs]
  have hy : Degree q (t • v + y) := fun s hs => by simp [hv s hs, h.dy s hs]
  have e := h.bound _ _ hx hy
  rw [wedge_al,wedge_ar,wedge_ar,wedge_singleL,wedge_singleR,wedge_singleL,
    wedge_singleR,smul_smul] at e
  rw [pow_two,smul_add,← add_assoc _ _ (wedge x y),← add_assoc,
    add_assoc _ (t • wedge x v) _]
  exact e

theorem Maximizes.hessian (h : Maximizes p q x y) (hu : Degree p u) (hv : Degree q v) :
    Fock.sq (wedge u y + wedge x v) + 2 * ip (wedge u v) (wedge x y) ≤
      Fock.sq (wedge x y) * (Fock.sq u + Fock.sq v + 4 * ip u x * ip v y) := by
  apply quadratic_le (c:= Fock.sq (wedge x y) * Fock.sq u * Fock.sq v -
    Fock.sq (wedge u v))
  intro t
  have hx := variation_line h hu hv t
  have hy := variation_line h hu hv (-t)
  simp only [sq_expand,h.nx,h.ny,ip_comm (wedge u v) (_ + _),ip_add,ip_smul] at hx hy
  rw [ip_comm (wedge u v)]
  linarith only [hx,hy]

end
end B26.Color

namespace B26.Color
open Fock Finset
open scoped ComplexConjugate
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι]
variable {p q : ℕ} {x y u v : State ι}

omit [LinearOrder ι] in
lemma ip_as_real (x y : State ι) : ip x y = (innerC x y).re := by
  simp [innerC,Complex.re_sum,ip]

omit [LinearOrder ι] in
lemma phase_norm {z : ℂ} (hz : ‖z‖ = 1) (u : State ι) : Fock.sq (z • u) = Fock.sq u := by
  simp [sq_eq,hz]

omit [LinearOrder ι] in
lemma phase_add (u v : State ι) :
    Fock.sq (u + v) + Fock.sq (Complex.I • u + (-Complex.I) • v) =
      2 * (Fock.sq u + Fock.sq v) := by
  have hs (x y : State ι) : Fock.sq (x + y) = Fock.sq x + 2 * ip x y + Fock.sq y := by
    simpa using sq_expand 1 x y
  rw [hs,hs,phase_norm Complex.norm_I,phase_norm (by simp),ip_as_real,ip_as_real,
    innerC_smul,innerC_smul',← mul_assoc]
  simp [Complex.I_mul_I]
  ring

theorem Maximizes.phase_average (h : Maximizes p q x y) (hu : Degree p u) (hv : Degree q v) :
    Fock.sq (wedge u y) + Fock.sq (wedge x v) + 2 * ip (wedge u v) (wedge x y) ≤
      Fock.sq (wedge x y) * (Fock.sq u + Fock.sq v + 2 * (innerC u x * innerC v y).re) := by
  have h₁ := h.hessian hu hv
  have h₂ := h.hessian (u:=Complex.I • u) (v:=(-Complex.I) • v)
    (fun s hs => by simp [hu s hs]) (fun s hs => by simp [hv s hs])
  rw [wedge_cl,wedge_cr,wedge_cl,wedge_cr,smul_smul,
    show Complex.I * -Complex.I = 1 by simp,one_smul,phase_norm Complex.norm_I,
    phase_norm (by simp)] at h₂
  have eq := phase_add (wedge u y) (wedge x v)
  rw [ip_as_real u,ip_as_real v] at h₁
  rw [ip_as_real _ x,ip_as_real _ y,innerC_smul,innerC_smul] at h₂
  simp only [map_neg, Complex.conj_I,neg_neg,Complex.neg_re,Complex.neg_im,Complex.mul_re,
    Complex.I_re,Complex.I_im] at h₂
  rw [Complex.mul_re]
  linarith only [h₁,h₂,eq]

end
end B26.Color

namespace B26.Color
open Fock Finset
open scoped ComplexConjugate
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι]
variable {p q r : ℕ} {x y u v : State ι}

omit [LinearOrder ι] in
lemma along_complex {z : ℂ} (he : innerC u v = Fock.sq v * z) :
    Fock.sq v * ‖z‖^2 ≤ Fock.sq u := by
  have h₀ := sq_nn (u + (-conj z) • v)
  have ht : Fock.sq (u + (-conj z) • v) =
      Fock.sq u - Fock.sq v * ‖z‖^2 := by
    apply Complex.ofReal_injective
    rw [← innerC_self,innerC_add,innerC_add',innerC_add',innerC_smul',
      innerC_smul,innerC_smul,innerC_smul',← innerC_flip u v,he,innerC_self,innerC_self]
    simp only [map_mul,map_neg,Complex.conj_ofReal,starRingEnd_self_apply,
      Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,← Complex.conj_mul']
    ring
  linarith

omit [LinearOrder ι] in
lemma innerC_rscale (x y : State ι) (s : ℝ) : innerC x (s • y) = s * innerC x y := by
  rw [← Complex.coe_smul,innerC_smul']

lemma Maximizes.project (h : Maximizes p q x y) (v : State ι) :
    Fock.sq (wedge x y) * ‖innerC v y‖^2 ≤ Fock.sq (wedge x v) := by
  apply along_complex
  rw [← inner_rightCut,h.right,innerC_rscale]

lemma Maximizes.cut_inner (h : Maximizes p q x y) (u : State ι) :
    innerC (rightCut u (wedge x y)) y = Fock.sq (wedge x y) * conj (innerC u x) := by
  rw [← innerC_flip,inner_rightCut,← inner_leftCut,h.left,innerC_rscale,
    map_mul,Complex.conj_ofReal]

theorem Maximizes.combined (h : Maximizes p q x y) (hu : Degree p u) :
    Fock.sq (wedge x y)^2 * Fock.sq (wedge u y) +
      Fock.sq (wedge x (rightCut u (wedge x y))) +
      Fock.sq (wedge x y) * Fock.sq (rightCut u (wedge x y)) ≤
      Fock.sq (wedge x y)^3 * (Fock.sq u + 2 * ‖innerC u x‖^2) := by
  let g := Fock.sq (wedge x y)
  have hd : Degree p (g • u) := fun s hs => by simp [hu s hs]
  have he := h.phase_average hd (rightCut_degree hu (wedge_deg h.dx h.dy))
  have e : (innerC (g • u) x * innerC (rightCut u (wedge x y)) y).re =
      g^2 * ‖innerC u x‖^2 := by
    rw [h.cut_inner,← Complex.coe_smul,innerC_smul,Complex.conj_ofReal]
    change (↑g * innerC u x * (↑g * conj (innerC u x))).re = _
    rw [mul_mul_mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
    simp [pow_two]
  rw [e,wedge_singleL,wedge_singleL,ip_smul,← cut_adjoint,sq_scale,sq_scale] at he
  unfold g at he
  unfold Fock.sq at *
  linarith only [he]

end
end B26.Color

namespace B26.Color
open Fock Finset
open scoped ComplexConjugate
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι]
variable {p q r : ℕ} {x y u : State ι} {D : ℝ}

theorem Maximizes.tangent (h : Maximizes p q x y) (hu : Degree p u)
    (hp : 0 < Fock.sq (wedge x y)) :
    Fock.sq (wedge x y) * Fock.sq (wedge u y) + Fock.sq (rightCut u (wedge x y)) ≤
      Fock.sq (wedge x y)^2 * (Fock.sq u + ‖innerC u x‖^2) := by
  have h₁ := h.project (rightCut u (wedge x y))
  rw [h.cut_inner,norm_mul,Complex.norm_real,Real.norm_of_nonneg hp.le,
      RCLike.norm_conj,mul_pow] at h₁
  apply le_of_mul_le_mul_left _ hp
  linarith only [h₁,h.combined hu]

theorem Worst.joint_tangent (h : Worst p q r x y D) (he : Even r) (hu : Degree p u) :
    Fock.sq (wedge u y) + Fock.sq (wedge u (third x y)) ≤
      Fock.sq (wedge x y) * (Fock.sq u + ‖innerC u x‖^2) := by
  have h₁ := h.toMaximizes.tangent hu h.positive
  have e := h.pair_cut he hu
  rw [wedge_swap h.dy h.dx,rightCut_scale,sq_scale,pow_right_comm,neg_sq,one_pow,
    one_pow,one_mul] at e
  apply le_of_mul_le_mul_left _ h.positive
  linarith only [h₁,e]

end
end B26.Color
