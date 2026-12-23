import FamilyBound
import FiveFamily

/-!
# The target ratio as a quotient of polynomials

The certificates contain the ratio in terms of the number n of steps.
-/

namespace B26.Color
open B26.Fock
noncomputable section

lemma yang_three (b c : ℕ) :
    yang b 3 c = ((b:ℝ)+1)*(b+2)*(b+3)*(c+1)*(c+2)*(c+3)/
      (6*(b+c+1)*(b+c+2)*(b+c+3)) := by
  unfold yang
  rw [show 3+c=c+3 by omega, show b+3+c=b+c+3 by omega]
  simp only [show (3:ℕ) = 1+1+1 by rfl, ← Nat.add_assoc, fac_succ,
    Nat.cast_add, Nat.cast_one, Nat.cast_zero, fac_zero]
  have hb := fac_pos b
  have hc := fac_pos c
  have hd := fac_pos (b+c)
  field_simp
  ring

/-- For a fixed number of holes the certificate has n = 0. -/
lemma fixed_ratio {u v : ℤ} (hv : 0 < v) {F : ℝ}
    (h : Coef.at' ((0:ℕ):ℝ) [v] * F ≤ Coef.at' ((0:ℕ):ℝ) [u]) : F ≤ u/v := by
  simp only [Coef.at_cons, Coef.at_nil, mul_zero, add_zero] at h
  have : (0:ℝ) < v := by exact_mod_cast hv
  rw [le_div_iff₀ this]
  linarith

end
end B26.Color
