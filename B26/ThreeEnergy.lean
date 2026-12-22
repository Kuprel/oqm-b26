import B26.ThreeCap

/-! Combining the weighted contraction identity and the alternating residual. -/
namespace B26.Color.ThreeSharp
noncomputable section

variable {b c F U X Z P S T M L E R Q : ℝ}

theorem combine (hc : 0 ≤ c)
    (hl : L=T-M)
    (h1 : E-M+U*(P-X) ≤ 3*S)
    (h2 : T^2+L-R ≤ Q)
    (h3 : 2*(Q+E-T) ≤ (c+3)*(E-R/3)) :
    (c+3)*L+(c-3)*R/3 ≤ (c+3)*T-2*T^2-(c+1)*U*(P-X)+3*(c+1)*S := by
  rw [hl] at *
  linear_combination (c+1)*h1 + 2*h2 + h3

theorem reduce_energy (p : Range b c)
    (hf : target b c < F) (hu : U=(c+2)/c*(F-1))
    (ht : T=U+S) (hs : S=X-2*(F-1)/c) (hp : P=3-X-Z)
    (hz : Z ≤ zbase b c - coef b c*S - beta b c*(F-target b c))
    (he : (c+3)*L+(c-3)*R/3 ≤ (c+3)*T-2*T^2-(c+1)*U*(P-X)+3*(c+1)*S) :
    (c+3)*L+(c-3)*R/3 ≤ S*(4*c+6+(2*c-2-(c+1)*coef b c)*U) := by
  have hb := p.bpos
  have hc := p.cpos
  have sh := p.shift hu
  have f := sub_pos.mpr hf
  have u : 0 < U := by
    rw [sh]
    exact add_pos p.tpos (by positivity)
  have x : X = 2*U/(c+2)+S := by rw [hs,hu]; field_simp; ring
  have bal : 2*c/(c+2)*U+(c+1)*zbase b c-2*c =
      2*(F-target b c) := by
    rw [sh]
    unfold base zbase
    field_simp
    ring
  have be : 2 ≤ (c+1)*beta b c := by
    unfold beta
    rw [← sub_nonneg]
    field_simp
    ring_nf
    positivity
  have hh := mul_le_mul_of_nonneg_right be f.le
  have z : 2*c/(c+2)*U+(c+1)*Z-2*c ≤ -(c+1)*coef b c*S := by
    linear_combination (c+1)*hz + hh + bal
  apply he.trans
  rw [ht,hp,x]
  have e : 2*c/(c+2) = 2-4/(c+2) := by field_simp; ring
  rw [e] at z
  have d := mul_inv_cancel₀ (show c+2 ≠ 0 by positivity)
  linear_combination U*z + 2*sq_nonneg S + 4*U^2*d

lemma cap_ratio {g k J t : ℝ} (ht : 0 < t) (hu : t ≤ U)
    (hj : 0 ≤ J) (hs : S ≤ J) (hk : 0 ≤ k)
    (h : J*(g+k*t) ≤ 5/16*(J+t))
    (hg' : 5/16 ≤ g) (he : L ≤ S*(g+k*U)) : 16*L ≤ 5*(U+S) := by
  have a : J*k ≤ 5/16 := by
    apply le_of_mul_le_mul_right _ ht
    nlinarith only [h,mul_le_mul_of_nonneg_left hg' hj]
  have sub := sub_nonneg.mpr hu
  have b : J*(g+k*U) ≤ 5/16*(J+U) := by
    linear_combination h + (U-t)*a
  have u := ht.trans_le hu
  have c := mul_le_mul_of_nonneg_right hs
    (show 0 ≤ g+k*U-5/16 by linarith only [hg',mul_nonneg hk u.le])
  linarith only [c,b,he]

theorem concentrated (p : Range b c) (ht : T=U+S)
    (hb : base b c ≤ U) (hs' : S ≤ limit b c)
    (he : (c+3)*L+(c-3)*R/3 ≤ S*(4*c+6+(2*c-2-(c+1)*coef b c)*U))
    (hr : L+T*S ≤ R) (hr' : c=2 → R ≤ 3*(U+6)*S) :
    16*L ≤ 5*T := by
  rw [ht]
  rcases p.split with ⟨rfl,h⟩|h
  · have h0 : 0 ≤ (3-3*coef b 2)/5 := by
      obtain ⟨j,hj,rfl⟩ := exists_nonneg_add_of_le h
      unfold coef
      field_simp
      ring_nf
      positivity
    apply cap_ratio p.tpos hb p.jpos.le hs' h0 (cap_two h) (by norm_num)
    linarith only [he,hr' rfl]
  · apply cap_ratio p.tpos hb p.jpos.le hs' (p.slpos h) (cap_big p.hb h)
        (by norm_num)
    have hc := p.cpos
    have r : L+U*S ≤ R := by rw [ht] at hr; nlinarith only [hr,sq_nonneg S]
    unfold slope
    field_simp
    linarith only [he,mul_le_mul_of_nonneg_left r (sub_nonneg.mpr h)]

end
end B26.Color.ThreeSharp
