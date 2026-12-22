import B26.Spectral
import B26.NoThree
import B26.Convolution

/-! Newton expansion of the binomial coefficient on the even eigenvalues. -/
namespace B26.Color.Ladder
open Finset
noncomputable section

def evenBasis (c j : ℕ) : ℕ → ℝ
  | 0 => 1
  | k+1 => (eigenvalue (2*c) j - eigenvalue (2*c) (2*k)) * evenBasis c j k

lemma pascal (h : ℕ) (v : ℕ → ℝ) :
    (∑ k ∈ range (h+1), (h.choose k:ℝ) * (v k + v (k+1))) =
      ∑ k ∈ range (h+1+1), ((h+1).choose k:ℝ) * v k := by
  have e : (∑ k ∈ range (h+1), (h.choose k:ℝ) * v k) =
      (∑ k ∈ range (h+1), (h.choose (k+1):ℝ) * v (k+1)) + v 0 := by
    have h0 := sum_range_succ' (fun k => (h.choose k:ℝ) * v k) (h+1)
    rw [sum_range_succ] at h0
    simpa using h0
  conv_rhs => rw [sum_range_succ']
  simp only [mul_add,sum_add_distrib,Nat.choose_zero_right,Nat.cast_one,one_mul,
    Nat.choose_succ_succ', Nat.cast_add,add_mul]
  rw [e]
  ring

lemma shift_sum (h : ℕ) (v : ℕ → ℝ) :
    (∑ k ∈ range (h+1), (h.choose k:ℝ) * (k:ℝ) * v k) =
      ∑ k ∈ range (h+1), (h.choose k:ℝ) * ((h:ℝ)-k) * v (k+1) := by
  have e := sum_range_succ' (fun k => (h.choose k:ℝ) * (k:ℝ) * v k) (h+1)
  rw [sum_range_succ] at e
  simp only [Nat.choose_succ_self,Nat.cast_zero,zero_mul,mul_zero,add_zero] at e
  rw [e]
  refine sum_congr rfl fun k hk => ?_
  have hu := congrArg (fun n : ℕ => (n:ℝ)) (Nat.choose_succ_right_eq h k)
  simp only [Nat.cast_mul,Nat.cast_sub (mem_range_succ_iff.mp hk)] at hu
  rw [hu]

lemma weighted_shift (t h : ℕ) (v : ℕ → ℝ) :
    (∑ k ∈ range (h+1), (h.choose k:ℝ) *
      ((((t:ℝ)+2*h+2)+2*k)*v k + ((t:ℝ)+2*k+2)*v (k+1))) =
    ((t:ℝ)+2*h+2) * ∑ k ∈ range (h+1+1), ((h+1).choose k:ℝ) * v k := by
  rw [← pascal]
  apply sub_eq_zero.mp
  refine Eq.trans (b:=2*((∑ k ∈ range (h+1), (h.choose k:ℝ) * (k:ℝ) * v k) -
      ∑ k ∈ range (h+1), (h.choose k:ℝ) * ((h:ℝ)-k) * v (k+1))) ?_ ?_
  · rw [mul_sum,← sum_sub_distrib,← sum_sub_distrib,mul_sum]
    refine sum_congr rfl fun k _ => ?_
    ring
  rw [shift_sum,sub_self,mul_zero]

lemma basis_step (t h j k : ℕ) :
    (((j:ℝ)+t+1)*(j+t+2*h+2)) *
      (evenBasis (t+h+1) j k / fac (t+1+2*k)) =
      (((t:ℝ)+2*h+2)+2*k)*(evenBasis (t+h+1) j k / fac (t+2*k)) +
        ((t:ℝ)+2*k+2)*(evenBasis (t+h+1) j (k+1) / fac (t+2*(k+1))) := by
  rw [evenBasis,show t+1+2*k=t+2*k+1 by omega,
    show t+2*(k+1)=t+2*k+1+1 by omega,fac_succ (t+2*k+1),fac_succ (t+2*k)]
  unfold eigenvalue
  push_cast
  have hf := fac_pos (t+2*k)
  field_simp
  ring

theorem shell (t h j : ℕ) :
    fac (j+t+2*h) / (fac (j+t) * fac (t+2*h)) =
      ∑ k ∈ range (h+1), (h.choose k:ℝ) * (evenBasis (t+h) j k / fac (t+2*k)) := by
  induction h generalizing t with
  | zero =>
    simp only [Nat.mul_zero,add_zero,zero_add,sum_range_one,evenBasis,Nat.choose_zero_right,
      Nat.cast_one,one_mul]
    have hj := fac_pos (j+t)
    have ht := fac_pos t
    field_simp
  | succ h ih =>
    have e := ih (t+1)
    rw [show t+1+h=t+h+1 by omega] at e
    rw [← Nat.add_assoc t h 1]
    apply mul_left_cancel₀ (show (t:ℝ)+2*h+2 ≠ 0 by positivity)
    rw [← weighted_shift t h (fun k => evenBasis (t+h+1) j k / fac (t+2*k))]
    refine Eq.trans (b:=(((j:ℝ)+t+1)*(j+t+2*h+2)) *
      (fac (j+(t+1)+2*h) / (fac (j+(t+1)) * fac (t+1+2*h)))) ?_ ?_
    · rw [show j+t+2*(h+1)=j+(t+1)+2*h+1 by omega,
        show t+2*(h+1)=t+1+2*h+1 by omega,fac_succ (j+(t+1)+2*h),
        fac_succ (t+1+2*h),← Nat.add_assoc j t 1,fac_succ (j+t)]
      push_cast
      have h1 := fac_pos (j+t)
      have h2 := fac_pos (t+1+2*h)
      field_simp
      ring
    rw [e,mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_left_comm,basis_step]

theorem interpolate (c j : ℕ) :
    ((2*c+j).choose j:ℝ) =
      ∑ k ∈ range (c+1), (c.choose k:ℝ) / fac (2*k) * evenBasis c j k := by
  have h := shell 0 c j
  simp only [zero_add,add_zero] at h
  rw [Nat.add_comm,← show fac (j+2*c) / (fac j * fac (2*c)) = ((j+2*c).choose j:ℝ) by
    apply (div_eq_iff (mul_pos (fac_pos _) (fac_pos _)).ne').mpr
    rw [← mul_assoc,Nat.choose_symm_add]
    unfold fac
    exact_mod_cast (Nat.add_choose_mul_factorial_mul_factorial j (2*c)).symm,h]
  refine sum_congr rfl fun k _ => ?_
  ring

end
end B26.Color.Ladder

/-! A precise test on the contraction weights at a largest ratio. -/
namespace B26.Color.Ladder
open Finset B26.Fock
noncomputable section

def model (a b c k : ℕ) : ℝ :=
  (a.choose k:ℝ) * (b.choose k:ℝ) / ((a+b+c).choose k:ℝ)

lemma model_sum (a b c : ℕ) :
    ∑ k ∈ range (c+1), (c.choose k:ℝ) * model a b c k = yang a b c := by
  rw [← yang_cycle c a b,yang_choose,eq_div_iff]
  · rw [sum_mul,← Nat.cast_mul,← choose_triple_sum,Nat.cast_sum]
    refine sum_congr rfl fun k hk => ?_
    have h := mem_range_succ_iff.mp hk
    have hp : 0 < ((c+a+b).choose k:ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
    have e : ((c+a+b).choose c:ℝ) * (c.choose k:ℝ) =
        ((c+a+b).choose k:ℝ) * ((c+a+b-k).choose (c-k):ℝ) := by
      exact_mod_cast Nat.choose_mul h
    rw [model,show a+b+c=c+a+b by omega]
    push_cast
    field_simp
    linear_combination (a.choose k:ℝ) * (b.choose k:ℝ) * e
  · exact_mod_cast (Nat.choose_pos (show c ≤ c+a+b by omega)).ne'

def evenMoment (q c : ℕ) (Q : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ range (q+1), evenBasis c i k / fac (2*k) * Q i

def oddCost (q c : ℕ) (Q : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range (q+1), (1-(-1:ℝ)^i) * (2*c+i).choose i * Q i

lemma oddCost_nn {Q : ℕ → ℝ} (h : ∀ i, 0 ≤ Q i) (q c : ℕ) :
    0 ≤ oddCost q c Q := by
  refine sum_nonneg fun i _ => mul_nonneg (mul_nonneg ?_ (by positivity)) (h i)
  rcases Nat.even_or_odd i with he|ho
  · rw [he.neg_one_pow,sub_self]
  · rw [ho.neg_one_pow]; norm_num

lemma cost_sum (q c : ℕ) (Q : ℕ → ℝ) :
    (∑ i ∈ range (q+1), (-1:ℝ)^i * (2*c+i).choose i * Q i) + oddCost q c Q =
      ∑ k ∈ range (c+1), (c.choose k:ℝ) * evenMoment q c Q k := by
  unfold oddCost evenMoment
  rw [← sum_add_distrib]
  simp only [mul_sum]
  rw [sum_comm (s:=range (c+1))]
  refine sum_congr rfl fun i _ => ?_
  rw [← add_mul,← add_mul,add_sub_cancel,one_mul,interpolate,sum_mul]
  refine sum_congr rfl fun k _ => ?_
  ring

def excess (a b c : ℕ) (D : ℝ) (Q : ℕ → ℝ) : ℝ :=
  ∑ k ∈ range c, (c.choose (k+1):ℝ) *
    (evenMoment (2*a+1) c Q (k+1) - D * model a b c (k+1))

theorem exact_excess {a b c : ℕ} {D : ℝ} {Q : ℕ → ℝ}
    (hn : ∑ i ∈ range (2*a+1+1), Q i = 1)
    (hf : (∑ i ∈ range (2*a+1+1), (-1:ℝ)^i * (2*c+i).choose i * Q i) = D * yang a b c) :
    excess a b c D Q = oddCost (2*a+1) c Q + (D-1) := by
  have e := cost_sum (2*a+1) c Q
  have h0 : evenMoment (2*a+1) c Q 0 = 1 := by simpa [evenMoment,evenBasis] using hn
  have h1 : model a b c 0 = 1 := by simp [model]
  rw [hf,← model_sum,sum_range_succ',sum_range_succ' (fun k => (c.choose k:ℝ) *
    evenMoment (2*a+1) c Q k),h0,h1,Nat.choose_zero_right,Nat.cast_one,one_mul] at e
  unfold excess
  simp only [mul_sub,sum_sub_distrib,mul_left_comm _ D,← mul_sum]
  linarith only [e]

variable {ι : Type} [LinearOrder ι] [Fintype ι]
variable {a b c : ℕ} {x y : State ι} {D : ℝ}

theorem violation (h : Worst (2*b+1) (2*a+1) (2*c) x y D) (hab : a ≤ b) :
    ∃ Q : ℕ → ℝ, (∀ i, 0 ≤ Q i) ∧
      (∑ i ∈ range (2*a+1+1), Q i) = 1 ∧
      (∀ k ≤ 2*a+1, traceMoment (2*a+1) k y x =
        ∑ i ∈ range (2*a+1+1), pairCoeff (2*c) i k * Q i) ∧
      oddCost (2*a+1) c Q < excess a b c D Q := by
  have hh := h.flip
  have hdim := hh.dim
  obtain ⟨Q,hQ,hn,mom,hf⟩ := spectral hh.dx hh.dy (by omega) hdim
  rw [hh.nx,hh.ny,one_mul] at hn
  rw [hh.sharp,factor,show (2*a+1)/2=a by omega,show (2*b+1)/2=b by omega,
    show (2*c)/2=c by omega] at hf
  refine ⟨Q,hQ,hn,mom,?_⟩
  rw [exact_excess hn hf.symm]
  exact lt_add_of_pos_right _ (sub_pos.mpr h.large)

end
end B26.Color.Ladder
