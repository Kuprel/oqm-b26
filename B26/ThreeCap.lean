import B26.ThreeConstants

/-! Turning a comparison at neighboring degrees into a concentration bound. -/
namespace B26.Color.ThreeSharp
noncomputable section

structure Range (b c : ℝ) : Prop where
  hb : 3 ≤ b
  hc : 2 ≤ c
  split : (c=2 ∧ 4 ≤ b) ∨ 3 ≤ c
  sep : c ≤ b+1 ∨ b+2 ≤ c

def beta (b c : ℝ) := c/(b*(c+1)) + (3*c+2)/(c+1)^2

variable {b c F U X Z P S T L E R : ℝ}

namespace Range

lemma bpos (p : Range b c) : 0 < b := by linarith [p.hb]
lemma cpos (p : Range b c) : 0 < c := by linarith [p.hc]
lemma sum (p : Range b c) : 7 ≤ b+c+1 := by
  rcases p.split with ⟨rfl,h⟩|h <;> linarith [p.hb]
lemma gpos (p : Range b c) : 0 < target b c := by
  have := p.bpos
  have := p.cpos
  unfold target
  positivity
lemma tpos (p : Range b c) : 0 < base b c := by
  have := p.bpos
  have := p.cpos
  unfold base
  positivity
lemma kpos (p : Range b c) : 0 < coef b c := coef_pos p.bpos p.cpos
lemma zpos (p : Range b c) : 0 < zbase b c := by
  have := p.bpos
  have := p.cpos
  unfold zbase
  positivity
lemma jpos (p : Range b c) : 0 < limit b c := by
  have := p.bpos
  have := p.kpos
  have := p.zpos
  unfold limit
  positivity
lemma bepos (p : Range b c) : 0 < beta b c := by
  have := p.bpos
  have := p.cpos
  unfold beta
  positivity

lemma becoef (p : Range b c) : 2*coef b c/c < beta b c := by
  have := p.bpos
  have := p.cpos
  unfold beta coef
  rw [← sub_pos]
  field_simp
  ring_nf
  positivity

lemma slpos (p : Range b c) (hc : 3 ≤ c) : 0 ≤ slope b c := by
  obtain ⟨j,hj,rfl⟩ := exists_nonneg_add_of_le p.hb
  obtain ⟨k,hk,rfl⟩ := exists_nonneg_add_of_le hc
  unfold slope coef
  field_simp
  ring_nf
  positivity

lemma shift (p : Range b c) (hu : U=(c+2)/c*(F-1)) :
    U = base b c + (c+2)/c*(F-target b c) := by
  have := p.bpos
  have := p.cpos
  rw [hu]
  unfold base target
  field_simp
  ring

lemma center (p : Range b c) (hs : S=X-2*(F-1)/c)
    (h : (b+1)*(c+1)*c^2*(F-1+X) ≤ b*(c+2)*((c+1)^2*(2+F-Z)-(4*c+3)*F)) :
    Z ≤ zbase b c - coef b c*S - beta b c*(F-target b c) := by
  have := p.bpos
  have := p.cpos
  rw [hs]
  unfold zbase coef beta target
  field_simp
  linarith only [h,mul_le_mul_of_nonneg_left h p.bpos.le,
    mul_le_mul_of_nonneg_left h p.cpos.le]

lemma zlimit (p : Range b c) (hf : target b c < F)
    (hz : 2*(F-1) ≤ (b+1/2)*Z) :
    zbase b c-Z ≤ zbase b c/(2*b+1) := by
  have := p.bpos
  have := p.cpos
  have h : 2*(target b c-1) ≤ (b+1/2)*Z := by linarith only [hf,hz]
  unfold target at h
  unfold zbase
  field_simp at h ⊢
  linarith only [h]

lemma slim (p : Range b c) (hf : target b c < F)
    (hz : 2*(F-1) ≤ (b+1/2)*Z)
    (h : Z ≤ zbase b c - coef b c*S - beta b c*(F-target b c)) :
    S ≤ limit b c := by
  have z := p.zlimit hf hz
  have e := mul_pos p.bepos (sub_pos.mpr hf)
  rw [limit, ← div_div, le_div_iff₀ p.kpos]
  linarith only [z,e,h]

lemma purity (p : Range b c) (hf : target b c < F) (hp : P=3-X-Z)
    (hs : S=X-2*(F-1)/c)
    (h : Z ≤ zbase b c - coef b c*S - beta b c*(F-target b c)) :
    1+2/(b+c+1)-P < (1/coef b c-1)*(zbase b c-Z) := by
  have := p.bpos
  have := p.cpos
  have e := mul_lt_mul_of_pos_right p.becoef (sub_pos.mpr hf)
  have a : 2*coef b c/c*(F-target b c)+coef b c*S =
      coef b c*(X-2*b/(b+c+1)) := by
    rw [hs]
    unfold target
    field_simp
    ring
  have d : zbase b c + 2*b/(b+c+1) = 2-2/(b+c+1) := by
    unfold zbase
    field_simp
    ring
  apply lt_of_mul_lt_mul_left _ p.kpos.le
  rw [← mul_assoc,mul_sub _ (1/coef b c) 1,mul_one_div,div_self p.kpos.ne',mul_one]
  rw [hp]
  linarith only [h,e,a,congrArg (fun v => coef b c * v) d]

end Range
end
end B26.Color.ThreeSharp
