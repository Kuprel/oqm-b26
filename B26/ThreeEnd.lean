import B26.ThreeSpread
import B26.ThreeEnergy

/-! Separation of the two scalar bounds on three-particle purity. -/
namespace B26.Color.ThreeSharp
noncomputable section
variable {b c S T U F X Z P L M μ ν e p t w a n δ W H A : ℝ}

lemma peak (ht : 0 < T) (he : e=1-μ) (hμ : μ ≤ 1) (hν : ν ≤ μ)
    (hM : M ≤ μ*A + ν*(T-A)) (ha : A ≤ μ*T)
    (hl : L=T-M) (h : 16*L ≤ 5*T)
    (ht' : t ≤ 1/7) (hs : w^2 ≤ μ*e^2/4)
    (hν' : ν ≤ μ*t+w+e) : e < 6/25 := by
  have hL : e*T*(1+μ-ν) ≤ L := by
    rw [hl,he]
    linarith only [hM,mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hν)]
  have g : e*(1+μ-ν) ≤ 5/16 := by
    apply le_of_mul_le_mul_right _ ht
    linarith only [hL,h]
  have hp : 0 ≤ e := by linarith
  have h5 : e ≤ 5/16 := by nlinarith only [g,hp,hν]
  have hm : 0 ≤ μ := by linarith
  by_contra! h6
  have h7 : μ ≤ (7/8)^2 := by linarith
  have q : w ≤ 7/16*e := by
    nlinarith only [hp,hs,mul_le_mul_of_nonneg_right h7 (sq_nonneg e)]
  have r : 13/7-(13/7+7/16)*e ≤ 1+μ-ν := by
    linarith only [hν',q,he,mul_le_mul_of_nonneg_left ht' hm]
  nlinarith only [h5,h6,g,mul_le_mul_of_nonneg_left r hp,
    mul_nonneg (sub_nonneg.mpr h5) (sub_nonneg.mpr h6)]

lemma bound_cross (ht : t ≤ 1/7) (hm : 0 ≤ μ) (he : e=1-μ)
    (he0 : 0 ≤ e) (hw : 4*μ*W ≤ e^2)
    (hc : (H-3*t)^2 ≤ (5-9*t)*W) :
    2*μ*(H-3*t) ≤ e*(27/14*(1-e/2)+3*(1/7-t)) := by
  let r := 1/7-t
  have hr : 0 ≤ r := sub_nonneg.mpr ht
  have ha : μ ≤ (1-e/2)^2 := by nlinarith [sq_nonneg e]
  have a : 5-9*t ≤ (27/14+3*r)^2 := by
    change 5 - 9*t ≤ (27/14 + 3*(1/7-t))^2
    nlinarith [sq_nonneg (1/7-t)]
  have h5 : 0 ≤ 5-9*t := by linarith
  have h1 : (2*μ*(H-3*t))^2 ≤ (e*(1-e/2)*(27/14+3*r))^2 := by
    calc
      _ ≤ e^2*μ*(5-9*t) := by
        linear_combination 4*μ^2*hc + μ*(5-9*t)*hw
      _ ≤ e^2*(1-e/2)^2*(27/14+3*r)^2 := by gcongr
      _ = _ := by ring
  have h2 : 0 ≤ 1-e/2 := by linarith
  have h3 : 2*μ*(H-3*t) ≤ e*(1-e/2)*(27/14+3*r) := by
    nlinarith only [h1,show 0 ≤ e*(1-e/2)*(27/14+3*r) by positivity]
  change _ ≤ e*(27/14*(1-e/2)+3*r)
  linarith only [h3,mul_nonneg (sq_nonneg e) hr]

def loss (e : ℝ) := e*(12/7-41/7*e+41/28*e^2)

lemma purity_loss (ht : t ≤ 1/7) (hm : 0 ≤ μ) (he : e=1-μ)
    (he0 : 0 ≤ e) (he1 : e ≤ 6/25)
    (hw : 4*μ*W ≤ e^2) (hc : (H-3*t)^2 ≤ (5-9*t)*W)
    (hp : P ≤ μ^2*(1+2*t+2*W)+2*μ*e*H+3*e^2) :
    loss e ≤ 1+2*t-P := by
  have h := bound_cross ht hm he he0 hw hc
  have aux := mul_nonneg (mul_nonneg he0 (sub_nonneg.mpr ht))
    (show 0 ≤ 2-7*e by linarith)
  have heq : μ=1-e := by linarith
  unfold loss
  have h1 := mul_le_mul_of_nonneg_left h he0
  have h2 := mul_le_mul_of_nonneg_left hw hm
  rw [heq] at hp h1 h2
  linarith only [hp,h1,h2,aux]

lemma loss_large (h : 1/8 ≤ e) (h' : e ≤ 6/25) : 9/100 < loss e := by
  have a := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h')
  have b := mul_nonneg a (show 0 ≤ 41/7-41/28*(e+1/8+6/25) by linarith)
  unfold loss
  linarith only [h,h',b]

lemma loss_small (h : 0 < e) (h' : e ≤ 1/8) : 9/10*e < loss e := by
  unfold loss
  linarith only [h,mul_le_mul_of_nonneg_left h' h.le,show 0 < e^3 by positivity]

theorem contradiction (r : Range b c) (he : 0 < e) (he' : e < 6/25)
    (hz : 0 ≤ zbase b c-Z) (hz' : zbase b c-Z ≤ zbase b c/(2*b+1))
    (hzs : zbase b c-Z ≤ e*(zbase b c + max (zbase b c-1) 0 + target b c*e/(2*b)))
    (hp : 1+2/(b+c+1)-P < (1/coef b c-1)*(zbase b c-Z))
    (hpl : loss e ≤ 1+2/(b+c+1)-P) : False := by
  have hb := r.bpos
  have hc := r.cpos
  have hG := r.gpos
  rcases le_or_gt (1/8:ℝ) e with h|h
  · have hu : 9/100 < (1/coef b c-1)*(zbase b c-Z) :=
      lt_trans (loss_large h he'.le) (lt_of_le_of_lt hpl hp)
    have k : 0 ≤ 1/coef b c-1 := by
      by_contra! hk
      linarith only [hu,mul_nonpos_of_nonpos_of_nonneg hk.le hz]
    have a := lt_of_lt_of_le hu (mul_le_mul_of_nonneg_left hz' k)
    rcases r.split with ⟨rfl,d⟩|d
    · exact (not_lt_of_ge (bound_large_two d)) a
    · exact (not_lt_of_ge (bound_large r.hb d)) a
  have hu := lt_trans (loss_small he h.le) (lt_of_le_of_lt hpl hp)
  have k : 0 ≤ 1/coef b c-1 := by
    by_contra! hk
    linarith only [hu,he,mul_nonpos_of_nonpos_of_nonneg hk.le hz]
  have a : 9/10 < (1/coef b c-1)*
      (zbase b c + max (zbase b c-1) 0 + target b c/(16*b)) := by
    have l : target b c*e/(2*b) ≤ target b c/(16*b) := by
      field_simp
      linarith only [h,mul_lt_mul_of_pos_left h hG]
    have d := mul_le_mul_of_nonneg_left
      (hzs.trans (mul_le_mul_of_nonneg_left (add_le_add_right l _) he.le)) k
    apply lt_of_mul_lt_mul_left _ he.le
    linarith only [hu,d]
  rcases r.sep with hd|hd
  · rw [max_eq_right (sub_nonpos.mpr (show zbase b c ≤ 1 by
        unfold zbase; field_simp; linarith)),add_zero] at a
    rcases r.split with ⟨rfl,d⟩|d
    · exact (not_lt_of_ge (bound_small_two d)) a
    · exact (not_lt_of_ge (bound_small r.hb d)) a
  rw [max_eq_left (sub_nonneg.mpr (show 1 ≤ zbase b c by
    unfold zbase; field_simp; linarith))] at a
  linarith only [a,bound_small_more r.hb hd]

end
end B26.Color.ThreeSharp
