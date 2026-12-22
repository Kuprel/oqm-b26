import B26.ThreeEnd

/-! The scalar implications of the new three-particle estimates. -/
namespace B26.Color.ThreeSharp
noncomputable section
open Finset

variable {b c F G H U X Z S P T E M L Q R n l μ e ν A W : ℝ}

theorem gap_control (hf : target b c < F)
    (hh : H*(μ+l*n)=F*μ) (hg : H ≤ target b c)
    (hm : 0 < μ) (hs : l+n=e) (hl : 0 ≤ l)
    (ht : 0 < H) :
    0 < e ∧ 4*μ*((target b c-H)/H) ≤ e^2 := by
  have ha : 0 < H*l*n := by
    linarith only [hh,mul_lt_mul_of_pos_right hf hm,mul_le_mul_of_nonneg_right hg hm.le]
  have hn : 0 < l*n := by rw [mul_assoc] at ha; exact pos_of_mul_pos_right ha ht.le
  have p : 4*μ*((target b c-H)/H) ≤ e^2 := by
    rw [← mul_div_assoc,div_le_iff₀ ht]
    rw [← hs]
    linarith only [hh,mul_lt_mul_of_pos_right hf hm,mul_nonneg ht.le (sq_nonneg (l-n))]
  have n0 := pos_of_mul_pos_right hn hl
  exact ⟨by linarith only [hs,n0,hl],p⟩

lemma project_z (r : Range b c) (he : e=1-μ) (hm : 0 < μ)
    (hn : 0 ≤ n) (hne : n ≤ e) (hh : H ≤ target b c)
    (hp : 4*μ*((target b c-H)/H) ≤ e^2) (ht : 0 < H)
    (hz : μ*(n+(1-n)*(zbase b c-2*(target b c-H)/b)) ≤ Z) :
    zbase b c-Z ≤ e*(zbase b c+max (zbase b c-1) 0+target b c*e/(2*b)) := by
  have hb := r.bpos
  have h0 : 0 ≤ e := hn.trans hne
  have h1 : μ*n ≤ e := by nlinarith
  have hmz := mul_le_mul_of_nonneg_left
    (le_max_left (zbase b c-1) 0) (mul_nonneg hm.le hn)
  have hh1 := mul_le_mul_of_nonneg_right h1 (le_max_right (zbase b c-1) 0)
  have d : 4*μ*(target b c-H) ≤ target b c *e^2 := by
    rw [← mul_div_assoc,div_le_iff₀ ht] at hp
    linarith only [hp,mul_le_mul_of_nonneg_left hh (sq_nonneg e)]
  have k : μ*(1-n)*2*(target b c-H)/b ≤ e*(target b c*e/(2*b)) := by
    field_simp
    linarith only [d,mul_nonneg (mul_nonneg hm.le hn) (sub_nonneg.mpr hh)]
  rw [mul_div_assoc] at k
  rw [mul_div_assoc 2 _ b] at hz
  linarith only [hz,k,hmz,hh1,congrArg (fun y => zbase b c * y) he]

theorem moment_control (r : Range b c)
    (hf : target b c < F) (hx : 2*(F-1) ≤ c*X) (hz : 2*(F-1) ≤ (b+1/2)*Z)
    (ht : T=F-1+X) (hp : P=3-X-Z) (hl : L=T-M)
    (h : (b+1)*(c+1)*c^2*(F-1+X) ≤ b*(c+2)*((c+1)^2*(2+F-Z)-(4*c+3)*F))
    (h1 : E-M+(c+2)/c*(F-1)*(P-X) ≤ 3*(X-2*(F-1)/c))
    (h2 : T^2+L-R ≤ Q) (h3 : 2*(Q+E-T) ≤ (c+3)*(E-R/3))
    (hr : Q ≤ F/target b c*base b c*T)
    (hr' : c=2 → R ≤ 6*(F+2)*(X-2*(F-1)/c)) :
    base b c ≤ T ∧ 16*L ≤ 5*T ∧ 0 ≤ zbase b c-Z ∧ zbase b c-Z ≤ zbase b c/(2*b+1) ∧
    1+2/(b+c+1)-P < (1/coef b c-1)*(zbase b c-Z) := by
  have hb := r.bpos
  have hc := r.cpos
  let U := (c+2)/c*(F-1)
  let S := X-2*(F-1)/c
  have hs : 0 ≤ S := sub_nonneg.mpr ((div_le_iff₀ hc).mpr (by linarith only [hx]))
  have ts : T=U+S := by unfold U S; rw [ht]; field_simp; ring
  have hg := r.center (S:=S) rfl h
  have uk : base b c ≤ U := by
    rw [r.shift (U:=U) rfl]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr hf.le))
  have tb : base b c ≤ T := by linarith only [uk,hs,ts]
  have hh := mul_pos r.bepos (sub_pos.mpr hf)
  have zn : 0 ≤ zbase b c-Z := by linarith only [hg,mul_nonneg r.kpos.le hs,hh]
  refine ⟨tb,?_,zn,r.zlimit hf hz,r.purity hf hp rfl hg⟩
  have he := reduce_energy r hf (U:=U) rfl ts rfl hp hg (combine hc.le hl h1 h2 h3)
  apply concentrated r ts uk (r.slim hf hz hg) he
  · have hstep : F/target b c*base b c ≤ U := by
      rw [r.shift (U:=U) rfl]
      have x : (c+2)/c * target b c - base b c = (c+2)/c := by
        unfold target base
        field_simp
        ring
      have hG := r.gpos
      rw [div_mul_eq_mul_div,div_le_iff₀ hG]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hf.le)
        (show 0 ≤ (c+2)/c*target b c-base b c by rw [x]; positivity)]
    linarith only [hr,h2,mul_le_mul_of_nonneg_right hstep (r.tpos.le.trans tb),
      congrArg (fun y => T*y) ts]
  · intro g
    specialize hr' g
    change R ≤ 6*(F+2)*S at hr'
    unfold U
    rw [g]
    linarith only [hr']

end
end B26.Color.ThreeSharp
