import Overlaps

/-!
# The two comparison slacks in terms of overlaps
-/

namespace B26.Color
open Finset B26.Fock Ladder
noncomputable section

variable {ι : Type} [LinearOrder ι] [Fintype ι] {x y : State ι}

variable {k q r : ℕ}

/-- The energy after one deletion, from the overlaps of a form of degree p. -/
def slope (p : ℕ) (c : ℕ → ℝ) : ℝ := ∑ j ∈ range p, (-1:ℝ)^j * ((p:ℝ)-j) * c j

lemma deletion_slope (hy : Degree (k+1) y) (x : State ι) :
    ∑ i, Fock.sq (wedge (ann i y) x) = slope (k+1) fun j => traceMoment (k+1) j y x :=
  deletion_energy hy x

lemma self_slope (hy : Degree (k+1) y) :
    selfEnergy y = slope (k+1) fun j => traceMoment (k+1) j y y := by
  rw [← deletion_slope hy, selfEnergy]
  exact sum_congr rfl fun i _ => swap_energy hy (ann_deg (p := k) hy i)

/-- The energy of the product against y is a deletion energy of the companion pair. -/
lemma center_slope (h : Maximizes (k+1) q y x) (hd : Fintype.card ι = k+1+q+r)
    (hF : 0 < Fock.sq (wedge y x)) :
    cutOverlap (wedge y x) y / Fock.sq (wedge y x) =
      slope (k+1) fun j => traceMoment (k+1) j y (third x y) := by
  have e (i : ι) : Fock.sq (rightCut (ann i y) (wedge y x)) =
      Fock.sq (wedge y x) * Fock.sq (wedge (ann i y) (third x y)) := by
    rw [← sq_wedge_holes (ann_deg (p := k) h.dx i) (wedge_deg h.dx h.dy) (r := r) (by omega),
      third, wedge_singleR, sq_scale, inv_pow, Real.sq_sqrt (sq_nn _), wedge_swap h.dx h.dy]
    have s : holes (((-1:ℝ)^((k+1)*q)) • wedge x y) = ((-1:ℝ)^((k+1)*q)) • holes (wedge x y) := by
      funext s
      simp [holes]
      ring
    rw [← h.swapped_sq] at hF
    rw [s, wedge_singleR, sq_scale, sq_scale, pow_right_comm, neg_sq, one_pow, one_pow]
    simp only [one_mul]
    field_simp
  rw [cutOverlap, ← deletion_slope h.dx, sum_congr rfl fun i _ => e i, ← mul_sum,
    mul_div_cancel_left₀ _ hF.ne']

/-- Both slacks of a coupled estimate, by overlaps. -/
theorem slack_overlaps (h : Maximizes (k+1) q y x) (hd : Fintype.card ι = k+1+q+r)
    (hF : 0 < Fock.sq (wedge y x)) (u : ℝ) :
    Coupled.selfSlack q k r x y = factor (q-k) r (k+1+k) / factor (k+1) q r *
        (slope (k+1) fun j => traceMoment (k+1) j y y) - traceMoment (k+1) k y x ∧
    Coupled.centerSlack q k r u x y = factor (k+1) (q-k) (r+k) / factor (k+1) q r *
        ((slope (k+1) fun j => traceMoment (k+1) j y (third x y))
          - (2*u*(k+1:ℕ) - u^2*((k+1:ℕ)+(r:ℝ))) * Fock.sq (wedge y x))
        - (1-u)^2 * traceMoment (k+1) k y x := by
  simp only [Coupled.selfSlack, Coupled.centerSlack]
  rw [center_slope h hd hF, self_slope h.dx, overlap_trace (q := k)]
  exact ⟨rfl,rfl⟩

end
end B26.Color
