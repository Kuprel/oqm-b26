import Constant
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
Comparison of Yang's value with the bound from the weighted triple product. The quotient
is a product of the numbers `n!/nⁿ`, and one step in the first argument costs at most `e`.
-/
namespace B26.Entropy
noncomputable section

def v (n : ℕ) : ℝ := fac n / (n:ℝ)^n

def w (n : ℕ) : ℝ := ((n:ℝ)/(n+1))^n

lemma pow_self_pos (n : ℕ) : 0 < (n:ℝ)^n := by
  rcases Nat.eq_zero_or_pos n with rfl|h
  · simp
  · positivity

lemma v_pos (n : ℕ) : 0 < v n := div_pos (fac_pos n) (pow_self_pos n)

lemma w_pos (n : ℕ) : 0 < w n := by
  rcases Nat.eq_zero_or_pos n with rfl|h
  · simp [w]
  · unfold w; positivity

lemma v_succ (n : ℕ) : v (n+1) = w n * v n := by
  unfold v w
  rw [fac_succ,div_pow]
  have h1 := pow_self_pos n
  have h2 : (0:ℝ) < (n:ℝ)+1 := by positivity
  push_cast
  rw [pow_succ]
  field_simp

lemma w_step (n : ℕ) : w (n+1) ≤ w n := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · norm_num [w]
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h2 : (0:ℝ) < (n:ℝ)+1 := by positivity
  have key := one_add_mul_le_pow (a := -(1/((n:ℝ)+1)^2)) (by
    have : 1/((n:ℝ)+1)^2 ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    linarith) (n+1)
  have e1 : 1 + ((n+1:ℕ):ℝ) * -(1/((n:ℝ)+1)^2) = n/(n+1) := by
    push_cast; field_simp; ring
  have e2 : 1 + -(1/((n:ℝ)+1)^2) = (n/(n+1)) * ((n+2)/(n+1)) := by field_simp; ring
  rw [e1,e2,mul_pow] at key
  unfold w
  push_cast
  rw [show (n:ℝ)+1+1 = n+2 by ring]
  have hq : (0:ℝ) < n/(n+1) := by positivity
  have h3 : (((n:ℝ)+1)/(n+2))^(n+1) * (((n:ℝ)+2)/(n+1))^(n+1) = 1 := by
    rw [← mul_pow]
    have : ((n:ℝ)+1)/(n+2) * ((n+2)/(n+1)) = 1 := by field_simp
    rw [this,one_pow]
  have h4 : (0:ℝ) < (((n:ℝ)+1)/(n+2))^(n+1) := by positivity
  have h5 := mul_le_mul_of_nonneg_left key h4.le
  rw [pow_succ ((n:ℝ)/(n+1)) n] at h5
  have h6 : (((n:ℝ)+1)/(n+2))^(n+1) * ((n:ℝ)/(n+1)) ≤ ((n:ℝ)/(n+1))^n * ((n:ℝ)/(n+1)) := by
    refine h5.trans (le_of_eq ?_)
    linear_combination (((n:ℝ)/(n+1))^n * ((n:ℝ)/(n+1))) * h3
  exact le_of_mul_le_mul_right h6 hq

lemma w_anti : Antitone w := antitone_nat_of_succ_le w_step

lemma one_le_w (n : ℕ) : 1 ≤ Real.exp 1 * w n := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp only [w,pow_zero,mul_one]; linarith [Real.add_one_le_exp (1:ℝ)]
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h1 : ((n:ℝ)+1)/n ≤ Real.exp (1/n) := by
    have := Real.add_one_le_exp (1/(n:ℝ))
    refine le_trans (le_of_eq ?_) this
    field_simp; ring
  have h2 := pow_le_pow_left₀ (by positivity) h1 n
  rw [← Real.exp_nat_mul,mul_one_div_cancel hn'.ne'] at h2
  have h3 : (((n:ℝ)+1)/n)^n * w n = 1 := by
    unfold w
    rw [← mul_pow]
    have : ((n:ℝ)+1)/n * (n/(n+1)) = 1 := by field_simp
    rw [this,one_pow]
  exact h3.symm.le.trans (mul_le_mul_of_nonneg_right h2 (w_pos n).le)

theorem quotient (a b c : ℕ) :
    v b * v c * v (a+b+c) ≤ Real.exp 1^a * (v (a+b) * v (a+c) * v (b+c)) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hs : w (a+b+c) ≤ w (a+b) := w_anti (by omega)
    have h1 := one_le_w (a+c)
    have h2 : w (a+b+c) ≤ Real.exp 1 * (w (a+b) * w (a+c)) := by
      refine hs.trans ?_
      have := mul_le_mul_of_nonneg_left h1 (w_pos (a+b)).le
      linarith
    rw [show a+1+b+c = a+b+c+1 by omega,show a+1+b = a+b+1 by omega,
      show a+1+c = a+c+1 by omega,v_succ,v_succ,v_succ,pow_succ]
    have p1 : 0 ≤ v b * v c * v (a+b+c) :=
      (mul_pos (mul_pos (v_pos _) (v_pos _)) (v_pos _)).le
    have p2 : 0 ≤ Real.exp 1 * (w (a+b) * w (a+c)) :=
      (mul_pos (Real.exp_pos 1) (mul_pos (w_pos _) (w_pos _))).le
    have := mul_le_mul h2 ih p1 p2
    linarith

/-- The product of the weights over all pairs. -/
def product (a b c : ℕ) : ℝ :=
  (((a+b+c:ℕ):ℝ)*a/((a+b:ℕ)*(a+c:ℕ)))^a * (((a+b+c:ℕ):ℝ)*b/((a+b:ℕ)*(b+c:ℕ)))^b *
    (((a+b+c:ℕ):ℝ)*c/((a+c:ℕ)*(b+c:ℕ)))^c

lemma product_eq (a b c : ℕ) : product a b c * yang a b c * v a * (v b * v c * v (a+b+c)) =
    v (a+b) * v (a+c) * v (b+c) := by
  have e : product a b c =
      ((a+b+c:ℕ):ℝ)^(a+b+c) * (a:ℝ)^a * (b:ℝ)^b * (c:ℝ)^c /
        (((a+b:ℕ):ℝ)^(a+b) * ((a+c:ℕ):ℝ)^(a+c) * ((b+c:ℕ):ℝ)^(b+c)) := by
    unfold product
    simp only [div_pow,mul_pow]
    rw [div_mul_div_comm,div_mul_div_comm]
    congr 1 <;> · simp only [pow_add]; ring
  rw [e]
  unfold v yang
  have := pow_self_pos a
  have := pow_self_pos b
  have := pow_self_pos c
  have := pow_self_pos (a+b)
  have := pow_self_pos (a+c)
  have := pow_self_pos (b+c)
  have := pow_self_pos (a+b+c)
  have := fac_pos a
  have := fac_pos b
  have := fac_pos c
  have := fac_pos (a+b)
  have := fac_pos (a+c)
  have := fac_pos (b+c)
  have := fac_pos (a+b+c)
  field_simp

/-- The loss compared with Yang's value. -/
def loss (a : ℕ) : ℝ := fac a * Real.exp 1^a / (a:ℝ)^a

theorem one_le_product (a b c : ℕ) : 1 ≤ product a b c * (loss a * yang a b c) := by
  have h1 := quotient a b c
  have hp : 0 < v b * v c * v (a+b+c) := mul_pos (mul_pos (v_pos _) (v_pos _)) (v_pos _)
  rw [← product_eq] at h1
  have e : loss a = Real.exp 1^a * v a := by unfold loss v; ring
  rw [e]
  apply le_of_mul_le_mul_right _ hp
  linarith

theorem loss_le {a : ℕ} (ha : 1 ≤ a) : loss a ≤ Real.exp 1 * √a := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show a ≠ 0 by omega)
  have h := Stirling.stirlingSeq'_antitone (Nat.zero_le n)
  simp only [Function.comp_apply,Stirling.stirlingSeq] at h
  have ha' : (0:ℝ) < (n.succ:ℝ) := by positivity
  have hs : √(2*(n.succ:ℝ)) = √2 * √(n.succ:ℝ) := Real.sqrt_mul (by norm_num) _
  have e : loss n.succ = (n.succ.factorial / (√(2*(n.succ:ℝ)) * (n.succ/Real.exp 1)^n.succ)) *
      (√2 * √(n.succ:ℝ)) := by
    rw [hs]
    unfold loss fac
    have := Real.sqrt_pos.mpr ha'
    have h2 : 0 < √(2:ℝ) := by positivity
    rw [div_pow]
    field_simp
  rw [e]
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans (le_of_eq ?_)
  have h2 : 0 < √(2:ℝ) := by positivity
  norm_num
  field_simp

end
end B26.Entropy
