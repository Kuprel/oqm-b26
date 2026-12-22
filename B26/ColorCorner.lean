import B26.ColorCriterion
import B26.Cyclic
import B26.Locked

/-!
# Two merged colors on both sides

A single substitution reads the moments of the third state times the
attained value. We homogenize at the outset, so the identity holds at
zero without a continuity argument.
-/
namespace B26.Color
open Finset B26.Fock
open scoped ComplexConjugate
noncomputable section

/-- Send colors 1 and 2 entirely to color 2. -/
def fuse : Mat ℂ := mm (diagonal (fun i => if i = 1 then 0 else 1)) link

/-- In a monomial with first column sum q and (0,0) exponent m, this
substitution gives (1+t)^m t^(q-m). -/
def corner (t : ℂ) : Mat ℂ := fun i j =>
  if j = 0 then (if i = 0 then 1+t else t) else 1

def outerProbe (t : ℂ) : Mat ℂ := fun i j =>
  if i = j then 1 else if i = 0 ∧ j = 2 then 1 else if i = 2 ∧ j = 0 then -t else 0

lemma outer_rotate (t : ℂ) : outerProbe t = rotate (probe t) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [probe, outerProbe, rotate, mm, pivot, adj, shear, s23, eye]

lemma corner_factor (t : ℂ) :
    corner t = mm (adj fuse) (mm (pivot (outerProbe t)) fuse) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [corner, fuse, mm, adj, diagonal, link, pivot, outerProbe]

lemma corner_factor' (t : ℂ) :
    corner t = mm (adj fuse) (mm (mm (adj (shear 1)) (shear t)) fuse) := by
  rw [corner_factor]
  have h : pivot (outerProbe t) = mm (adj (shear 1)) (shear t) := by
    funext i j
    fin_cases i <;> fin_cases j <;> simp [outerProbe, pivot, mm, adj, shear]
  rw [h]

variable {ι : Type} [LinearOrder ι] [Fintype ι] {p q r : ℕ} {x y z : State ι}

theorem act_fuse (x y z : State ι) :
    act fuse (amp x y z) = amp x vacuum (wedge y z) := by
  rw [fuse, act_mul, act_link]
  funext s
  rcases s with ⟨a,b,c⟩
  simp only [act, block_diagonal, ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true,
    mono, merged, amp]
  by_cases hb : b = ∅
  · simp [hb, vacuum, cut, sign]
  · have h : b.card ≠ 0 := mt card_eq_zero.mp hb
    simp [vacuum, hb, zero_pow h]

lemma evaluate_fuse (A : Mat ℂ) (x y z : State ι) :
    evaluate (mm (adj fuse) (mm A fuse)) (orbit x y z) =
      evaluate A (orbit x vacuum (wedge y z)) := by
  rw [evaluate_orbit, act_mul, dot_adjoint, act_mul, act_fuse, evaluate_orbit]

lemma evaluate_last_smul (A : Mat ℂ) (x y z : State ι) (u : ℝ) :
    evaluate A (orbit x y (u • z)) = ((u^2 : ℝ) : ℂ) * evaluate A (orbit x y z) := by
  have h : amp x y (u • z) = (u : ℂ) • amp x y z := by
    funext s
    simp only [amp, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    ring
  rw [evaluate_orbit, h, dot_smul_left, act_smul, dot_smul_right, evaluate_orbit,
    Complex.conj_ofReal, Complex.ofReal_pow]
  ring

lemma probe_spectator (x y : State ι) {v w : State ι} (h : Fock.sq v = Fock.sq w) (t : ℂ) :
    evaluate (probe t) (orbit x y v) = evaluate (probe t) (orbit x y w) := by
  obtain ⟨u, hu⟩ := act_separate_all (adj (probe t)) x y
  rw [← probe_two t, evaluate_orbit, evaluate_orbit, dot_adjoint, dot_adjoint, hu, hu,
      dot_tensor_amp, dot_tensor_amp, innerC_self, innerC_self, h]

lemma outer_spectator (x : State ι) (hy : Degree q y) (hz : Degree r z)
    (ny : Fock.sq y = 1) (t : ℂ) :
    evaluate (outerProbe t) (orbit x vacuum z) = evaluate (outerProbe t) (orbit x y z) := by
  rw [outer_rotate, evaluate_rotate vac_deg hz, evaluate_rotate hy hz]
  exact probe_spectator x z (vac_sq.trans ny.symm) t

/-- Corner of P(y,y,x) reads the mixed moments of y and the normalized
complement z of x ∧ y. Only homogeneity and normalization are needed. -/
theorem corner_first (hx : Degree p x) (hy : Degree q y) (ny : Fock.sq y = 1)
    (hd : Fintype.card ι = p+q+r) (hp : 0 < Fock.sq (wedge x y)) (t : ℂ) :
    evaluate (corner t) (orbit y y x) =
      (Fock.sq (wedge x y) : ℂ) * evaluate (outerProbe t) (orbit y y (third x y)) := by
  have he : evaluate (pivot (outerProbe t)) (orbit y vacuum (wedge x y)) =
      evaluate (outerProbe t) (orbit y vacuum (holes (wedge x y))) :=
    cross_orbit _ _ (by simp [outerProbe]) _ _ (wedge_deg hx hy)
  rw [corner_factor, evaluate_fuse, wedge_swap hy hx, evaluate_last_smul,
    pow_right_comm, neg_sq, one_pow, one_pow, Complex.ofReal_one, one_mul, he,
    outer_spectator y hy (holes_degree hd (wedge_deg hx hy)) ny, third, evaluate_last_smul,
    inv_pow, Real.sq_sqrt hp.le, ← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ hp.ne', Complex.ofReal_one, one_mul]

/-- The reverse direction uses the stationary equation for a maximizing pair. -/
theorem Maximizes.corner_second (h : Maximizes p q x y) (hd : Fintype.card ι = p+q+r)
    (t : ℂ) :
    evaluate (corner t) (orbit y y (third x y)) =
      (Fock.sq (wedge x y) : ℂ) * evaluate (outerProbe t) (orbit y y x) := by
  let A := mm (adj (shear 1)) (shear t)
  have he : evaluate (pivot A) (orbit y vacuum x) = evaluate A (orbit y vacuum (holes x)) :=
    cross_orbit _ A (shear_last t) _ _ h.dx
  have ha : pivot A = outerProbe t := by
    funext i j
    fin_cases i <;> fin_cases j <;> simp [A, pivot, mm, adj, shear, outerProbe]
  rw [ha] at he
  rw [corner_factor', evaluate_fuse, h.third_product hd, evaluate_last_smul,
    Real.sq_sqrt (sq_nn _), ← he, outer_spectator y h.dy h.dx h.ny]

/-- Both triples of positive polynomials, with the same self moments and
both identifications of the multiplied mixed moments. -/
structure Linked (p q r : ℕ) (P Q S U V W : Poly Three) (F : ℝ) : Prop where
  first : Feasible q p r P Q S F
  second : Feasible q r p U V W F
  same : ∀ t, evaluate (probe t) P = evaluate (probe t) U
  forward : ∀ t, evaluate (corner t) P = (F : ℂ) * evaluate (outerProbe t) U
  reverse : ∀ t, evaluate (corner t) U = (F : ℂ) * evaluate (outerProbe t) P

theorem Maximizes.linked (h : Maximizes p q x y) (hd : Fintype.card ι = p+q+r)
    (hp : 0 < Fock.sq (wedge x y)) :
    Linked p q r
      (orbit y y x) (orbit y y (holes x)) (orbit y x (holes y))
      (orbit y y (third x y)) (orbit y y (holes (third x y))) (orbit y (third x y) (holes y))
      (Fock.sq (wedge x y)) := by
  have rot := h.rotate hd hp
  refine ⟨?_, ?_, probe_spectator y y (h.nx.trans rot.ny.symm),
    corner_first h.dx h.dy h.ny hd hp, h.corner_second hd⟩
  · rw [← h.swapped_sq]
    exact h.swap.feasible (by omega)
  · rw [← h.third_sq hd]
    exact rot.feasible (by omega)

end
end B26.Color
