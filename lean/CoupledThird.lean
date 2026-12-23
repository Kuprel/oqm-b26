import Slopes

/-!
# A third comparison at a largest ratio

The self energy of y also bounds its overlap with the companion state.
-/
namespace B26.Color.Coupled
open B26.Fock Ladder
noncomputable section

variable {ι : Type} [LinearOrder ι] [Fintype ι]
variable {p k r : ℕ} {x y : State ι} {D u : ℝ}

def thirdSlack (p k r : ℕ) (x y : State ι) : ℝ :=
  factor (r-k) p (k+1+k) / factor (k+1) p r * selfEnergy y - cutOverlap (third x y) y

theorem third_nonneg (h : Worst p (k+1) r x y D) (hle : k ≤ r) : 0 ≤ thirdSlack p k r x y := by
  have cmp := h.third_transfer hle
  rw [show factor p (k+1) r = factor (k+1) p r from yang_swap .., mul_comm] at cmp
  rw [thirdSlack, sub_nonneg, div_mul_eq_mul_div, le_div_iff₀ (factor_pos ..)]
  exact cmp

/-- The third slack by overlaps. -/
theorem third_overlaps (hy : Degree (k+1) y) : thirdSlack p k r x y =
    factor (r-k) p (k+1+k) / factor (k+1) p r *
      (slope (k+1) fun j => traceMoment (k+1) j y y) - traceMoment (k+1) k y (third x y) := by
  rw [thirdSlack, self_slope hy, overlap_trace (q := k)]

/-- An estimate for pairs that satisfy the third comparison. -/
def ThirdEstimate (ι : Type) [LinearOrder ι] [Fintype ι] (p k r : ℕ) (u : ℝ) : Prop :=
  ∀ x y : State ι, Maximizes (k+1) p y x → 0 ≤ thirdSlack p k r x y →
    factor (k+1) p r ≤ Fock.sq (wedge y x) →
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
      a * selfSlack p k r x y + b * centerSlack p k r u x y ≤
        factor (k+1) p r - Fock.sq (wedge y x)

theorem ThirdEstimate.exclude (hc : ThirdEstimate ι p k r u) (hk : Even k) (hp : k ≤ p)
    (hr : k ≤ r) (h : Worst p (k+1) r x y D) : False := by
  have hF : factor (k+1) p r < Fock.sq (wedge y x) := by
    rw [h.flip.sharp]
    exact lt_mul_of_one_lt_left (factor_pos ..) h.large
  obtain ⟨a,b,ha,hb,hs⟩ := hc x y h.flip.toMaximizes (third_nonneg h hr) hF.le
  exact (not_le_of_gt hF) (sub_nonneg.mp
    ((add_nonneg (mul_nonneg ha (self_nonneg h hp))
      (mul_nonneg hb (center_nonneg h hk hp u))).trans hs))

end
end B26.Color.Coupled
