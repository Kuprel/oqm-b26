import B26.Slope

/-! The derivative sum can be evaluated without the highest two
marginal orders for an odd input at a maximizing pair. -/
namespace B26.Color.Slope
open Finset B26.Fock
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι]
variable {p q r m n K : ℕ} {x y z : State ι} {D : ℝ}

theorem reverse (dx : Degree p x) (dy : Degree (q+1) y) :
    speed x y - speed y x = ((p:ℝ)-(q+1)) * Fock.sq (wedge x y) := by
  have eq (i : ι) : Fock.sq (wedge (ann i y) x) =
      Fock.sq (wedge (ann i x) y) - 2*ip (ann i (wedge x y)) (wedge (ann i x) y) +
        Fock.sq (ann i (wedge x y)) := by
    have h : (-1:ℝ) • ann i (wedge x y) + wedge (ann i x) y =
        (-((-1:ℝ)^p)) • wedge x (ann i y) := by
      rw [ann_wedge dx,neg_one_smul,neg_add,add_right_comm,neg_add_cancel,zero_add,
        neg_smul,← Complex.coe_smul]
      push_cast; rfl
    have he := congrArg Fock.sq h
    rw [sq_expand,sq_scale,neg_sq,neg_sq,pow_right_comm (-1:ℝ) p 2,neg_sq,one_pow,one_pow,one_mul] at he
    rw [swap_energy (ann_deg dy i) dx]
    linarith only [he]
  simp only [speed,eq,sum_add_distrib,sum_sub_distrib,← mul_sum,ann_bilinear dx,
    ann_trace (wedge_deg dx dy),Nat.cast_add,Nat.cast_one]
  unfold Fock.sq
  ring

def truncated (p k : ℕ) (x y : State ι) :=
  ∑ j ∈ range (p+1-k), (((j+k:ℕ):ℝ)-1)*((-1:ℝ)^(p-(j+k)) / ((j+k).factorial:ℝ)) *
    ordered (j+k) x x y y

lemma speeds (dx : Degree (p+1) x) (y : State ι) :
    speed x y = ∑ j ∈ range (p+2), (j:ℝ)*((-1:ℝ)^(p+1-j) / (j.factorial:ℝ)) *
      ordered j x x y y := by
  unfold speed
  simp_rw [fun i => alternating_all (ann_deg dx i) y]
  rw [sum_comm]
  conv_rhs => rw [sum_range_succ']
  simp only [Nat.cast_zero,zero_mul,add_zero,ordered,← mul_sum,Nat.succ_sub_succ_eq_sub]
  apply sum_congr rfl
  intro i hi
  rw [Nat.factorial_succ,Nat.cast_mul]
  have he : (0:ℝ) < ↑(i+1) := Nat.cast_pos.mpr (by omega)
  field_simp

theorem odd_reduced (h : Worst (p+1) q r x y D) (hp : (p+1)%2=1) :
    speed x y - Fock.sq (wedge x y) = truncated (p+1) 2 x y := by
  rw [speeds h.dx,alternating_all h.dx]
  rw [← sum_sub_distrib,show p+2=p+1+1 by omega,sum_range_succ',sum_range_succ']
  simp only [ordered_diag,h.orthogonal hp,(sq_zero_iff _).mpr rfl,mul_zero,zero_add,add_zero,
    Nat.cast_zero,Nat.cast_one,one_mul,sub_self]
  rw [truncated,show p+1+1-2=p by omega]
  apply sum_congr rfl
  intro i hi
  rw [show i+2=i+1+1 by omega]
  ring
end
end B26.Color.Slope
