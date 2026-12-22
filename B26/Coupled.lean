import B26.Centered

/-!
# Using two comparisons at a largest ratio

For a (k+1)-form y, compare the k-particle overlap with the self energy
of y and with the centered energy of y ∧ x. The centering parameter is
a fraction of the attained value. A certificate at one cut may charge
both slacks with nonnegative coefficients, even if the comparisons are
known only at a largest ratio over all cuts.
-/
namespace B26.Color.Coupled
open B26.Fock
noncomputable section

variable {ι : Type} [LinearOrder ι] [Fintype ι]
variable {p k r : ℕ} {x y : State ι} {D u : ℝ}

def selfSlack (p k r : ℕ) (x y : State ι) : ℝ :=
  factor (p-k) r (k+1+k) / factor (k+1) p r * selfEnergy y - cutOverlap x y

def centerSlack (p k r : ℕ) (u : ℝ) (x y : State ι) : ℝ :=
  let F := Fock.sq (wedge y x)
  factor (k+1) (p-k) (r+k) / factor (k+1) p r *
    (cutOverlap (wedge y x) y / F - (2*u*(k+1:ℕ) - u^2*((k+1:ℕ)+(r:ℝ)))*F)
      - (1-u)^2 * cutOverlap x y

theorem self_nonneg (h : Worst p (k+1) r x y D) (hle : k ≤ p) :
    0 ≤ selfSlack p k r x y := by
  have cmp := h.self_transfer hle
  rw [show factor p (k+1) r = factor (k+1) p r from yang_swap .., mul_comm] at cmp
  rw [selfSlack, sub_nonneg, div_mul_eq_mul_div, le_div_iff₀ (factor_pos ..)]
  exact cmp

theorem center_nonneg (h : Worst p (k+1) r x y D) (hk : Even k) (hle : k ≤ p) (u : ℝ) :
    0 ≤ centerSlack p k r u x y := by
  let F := Fock.sq (wedge y x)
  have hf : 0 < F := h.flip.positive
  have hd : D = F / factor (k+1) p r :=
    (eq_div_iff (factor_pos ..).ne').mpr h.flip.sharp.symm
  have cmp := h.flip.centered_transfer hk hle (u*F)
  rw [hd] at cmp
  unfold centerSlack
  dsimp only
  rw [← show F = Fock.sq (wedge y x) from rfl] at cmp ⊢
  apply nonneg_of_mul_nonneg_left _ (pow_pos hf 2)
  convert sub_nonneg.mpr cmp using 1 <;> try rfl
  have hg := factor_pos (k+1) p r
  field_simp
  ring

/-- An external inequality for maximizers at a single cut. It can
use the two orbital polynomials of (y,x) and (y,third x y). -/
def Estimate (ι : Type) [LinearOrder ι] [Fintype ι] (p k r : ℕ) (u : ℝ) : Prop :=
  ∀ x y : State ι, Maximizes (k+1) p y x → factor (k+1) p r ≤ Fock.sq (wedge y x) →
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
      a * selfSlack p k r x y + b * centerSlack p k r u x y ≤
        factor (k+1) p r - Fock.sq (wedge y x)

theorem Estimate.exclude (hc : Estimate ι p k r u) (hk : Even k) (hle : k ≤ p)
    (h : Worst p (k+1) r x y D) : False := by
  have hF : factor (k+1) p r < Fock.sq (wedge y x) := by
    rw [h.flip.sharp]
    exact lt_mul_of_one_lt_left (factor_pos ..) h.large
  obtain ⟨a,b,ha,hb,hs⟩ := hc x y h.flip.toMaximizes hF.le
  exact (not_le_of_gt hF) (sub_nonneg.mp
    ((add_nonneg (mul_nonneg ha (self_nonneg h hle))
      (mul_nonneg hb (center_nonneg h hk hle u))).trans hs))

end
end B26.Color.Coupled
