import B26.Removal

/-! A sum of squares for the loss of a second orbital. -/
namespace B26.Color.Removal
open Finset B26.Fock
noncomputable section

/-- At one less pair the three resulting coefficients form a
positive semidefinite quadratic constraint. -/
theorem weights {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (x y z : ℝ) :
    4*(a+b+c)*(a*y*z+b*z*x+c*x*y) ≤ ((b+c)*x+(a+c)*y+(a+b)*z)^2 := by
  apply le_of_mul_le_mul_left _ (show 0 < (a+c)*(b+c) by positivity)
  rw [← sub_nonneg]
  have e : (a+c)*(b+c)*(((b+c)*x+(a+c)*y+(a+b)*z)^2) -
      (a+c)*(b+c)*(4*(a+b+c)*(a*y*z+b*z*x+c*x*y)) =
      (a+b+c)*c*((b+c)*(x-z)-(a+c)*(y-z))^2 +
        a*b*((b+c)*(x-z)+(a+c)*(y-z))^2 := by ring
  rw [e]
  positivity

lemma down {a : ℕ} (ha : 0 < a) (b c : ℕ) :
    yang (a-1) b c * ((a:ℝ)+b) * (a+c) = yang a b c * ((a:ℝ)+b+c) * a := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  rw [Nat.succ_sub_one,Nat.succ_eq_add_one]
  unfold yang
  rw [show k+1+b=k+b+1 by omega,show k+1+c=k+c+1 by omega,
    show k+b+1+c=k+b+c+1 by omega]
  simp only [fac_succ,Nat.cast_add,Nat.cast_one]
  have h1 := fac_pos k
  have h2 := fac_pos b
  have h3 := fac_pos c
  have h4 := fac_pos (k+b+c)
  field_simp
  ring

lemma weighted_down {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (X Y Z : ℝ) :
    4*(yang (a-1) b c*Y*Z + yang (b-1) c a*Z*X + yang (c-1) a b*X*Y)
    ≤ yang a b c * (X+Y+Z)^2 := by
  let x := X / ((b:ℝ)+c)
  let y := Y / ((a:ℝ)+c)
  let z := Z / ((a:ℝ)+b)
  have h1 : ((b:ℝ)+c)*x = X := mul_div_cancel₀ _ (by positivity)
  have h2 : ((a:ℝ)+c)*y = Y := mul_div_cancel₀ _ (by positivity)
  have h3 : ((a:ℝ)+b)*z = Z := mul_div_cancel₀ _ (by positivity)
  have e1 := down ha b c
  have e2 := down hb c a
  have e3 := down hc a b
  rw [← yang_cycle a b c] at e2
  rw [← yang_cycle b c a,← yang_cycle a b c] at e3
  have g := mul_le_mul_of_nonneg_left
    (weights (a:=(a:ℝ)) (b:=(b:ℝ)) (c:=(c:ℝ))
      (by positivity) (by positivity) (by positivity) x y z) (yang_pos a b c).le
  rw [← h1, ← h2, ← h3]
  linear_combination 4*y*z*e1 + 4*z*x*e2 + 4*x*y*e3 + g

variable {ι : Type} [LinearOrder ι] [Fintype ι]

/-- Assuming the three individual product estimates in two fewer
orbitals, their sum is still bounded at the proposed constant. -/
theorem two_vacant {a b c p q r : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (A : Bound ι q r (yang (a-1) b c))
    (B : Bound ι r p (yang (b-1) c a))
    (C : Bound ι p q (yang (c-1) a b))
    {x y z : State ι} (dx : Degree p x) (dy : Degree q y) (dz : Degree r z) :
    4*pairSum x y z ≤ yang a b c * (mass3 x y z)^2 := by
  apply le_trans _ (weighted_down ha hb hc (Fock.sq x) (Fock.sq y) (Fock.sq z))
  unfold pairSum
  linear_combination 4*A y z dy dz + 4*B z x dz dx + 4*C x y dx dy

end
end B26.Color.Removal
