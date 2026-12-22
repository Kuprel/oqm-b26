import B26.ThreeCap

/-! A quantitative bound on the spread of the squared pair coefficients. -/
namespace B26.Color.ThreeSharp
noncomputable section
open Finset
variable {ι : Type*} {u v s H δ : ℝ}

theorem spread_factor (hu : 0 < u) (hv : 2 ≤ v) (huv : v ≤ u)
    (hs : 7 ≤ u+v+1) (hd : v=2 ∨ 3 ≤ v) (he : u=3 ∨ 4 ≤ u) :
    (v+1)/((u+v+1)*u)+1/v ≤ 1-(u+v+1)/(4*(u+1)) := by
  rcases hd with rfl|h
  · have h4 : 4 ≤ u := by linarith
    obtain ⟨a,ha,rfl⟩ := exists_nonneg_add_of_le h4
    rw [← sub_nonneg]
    field_simp
    ring_nf
    positivity
  rcases he with rfl|h4
  · obtain rfl : v = 3 := by linarith
    norm_num
  have h0 : 0 < v := by linarith
  have h1 : (v+1)/((u+v+1)*u) ≤ 5/36 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr huv) hu.le,
      mul_nonneg (sub_nonneg.mpr h4) hu.le,
      mul_nonneg (sub_nonneg.mpr h4) h0.le,h4,huv]
  have h2 : 1/v ≤ 1/3 := one_div_le_one_div_of_le (by norm_num) h
  have h3 : (u+v+1)/(4*(u+1)) ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  linarith only [h1,h2,h3]

lemma blank_square {p q ρ d : ℝ} (hh : 0 < H) (hq : 0 ≤ q) (hle : q ≤ 1)
    (hρ : 0 ≤ ρ) (h : H*ρ ≤ p*q) :
    H*(ρ-q*d)^2 ≤ ρ*p-2*H*ρ*d+H*q*d^2 := by
  by_cases e : q = 0
  · rw [e,mul_zero] at h
    have f : ρ = 0 := le_antisymm (nonpos_of_mul_nonpos_right h hh) hρ
    simp [e,f]
  apply le_of_mul_le_mul_left _ (show 0 < q from lt_of_le_of_ne hq (Ne.symm e))
  nlinarith only [mul_le_mul_of_nonneg_left h hρ, mul_le_mul_of_nonneg_right hle
    (mul_nonneg hh.le (sq_nonneg (ρ-q*d)))]

set_option maxHeartbeats 1400000 in
theorem spread (I : Finset ι) (ρ p q : ι → ℝ) (hu : 0 < u) (hv : 0 < v)
    (hs : s=u+v+1) (hs' : (I.card:ℝ)=s) (hh : 0 < H)
    (hδ : δ=target u v-H) (hd : 0 ≤ δ)
    (hf : (v+1)/(s*u)+1/v ≤ 1-s/(4*(u+1)))
    (hρ : ∀ i ∈ I, 0 ≤ ρ i)
    (hq : ∀ i ∈ I, 0 ≤ q i) (hle : ∀ i ∈ I, q i ≤ 1)
    (h : ∀ i ∈ I, H*ρ i ≤ p i*q i) (ht : ∑ i ∈ I, ρ i = 1)
    (hpa : ∑ i ∈ I, ρ i*p i ≤ (v+1)/s + δ/v)
    (hqa : ∑ i ∈ I, ρ i*q i ≤ (u+1)/s + δ/u) :
    ∑ i ∈ I, (ρ i-1/s)^2 ≤ δ/H := by
  have hs0 : 0 < s := by rw [hs]; positivity
  let r (i : ι) := ρ i-q i*(1/(u+1))
  have e (i : ι) (hi : i ∈ I) :
      H*(r i^2+r i*(1/(u+1))) ≤ ρ i*p i-H*(1/(u+1))*ρ i := by
    unfold r
    linear_combination blank_square (d:=1/(u+1)) hh (hq i hi) (hle i hi) (hρ i hi)
      (h i hi)
  have ee := sum_le_sum e
  rw [← mul_sum, sum_sub_distrib,← mul_sum,ht,mul_one] at ee
  have aa : (u+1)/s*((v+1)/s+δ/v-H*(1/(u+1))) = δ/v := by
    rw [hδ,target,hs]
    field_simp
    ring
  have e1 : (u+1)/s*(∑ i ∈ I, (r i^2+r i*(1/(u+1)))) ≤ δ/(v*H) := by
    rw [← div_div, le_div_iff₀ hh,← aa]
    have a := mul_le_mul_of_nonneg_left (ee.trans (sub_le_sub hpa le_rfl))
      (show 0 ≤ (u+1)/s by positivity)
    linarith only [a]
  have t (i : ι) :
      (1-s/(4*(u+1)))*(ρ i-1/s)^2 ≤ (u+1)/s*(r i^2+r i*(1/(u+1))) +
        (1/(u+1))*(ρ i*q i) - (1/s)*(ρ i-1/s) - (1/s)*ρ i := by
    unfold r
    have k := sq_nonneg (s*ρ i-1-2*(u+1)*ρ i+2*q i)
    field_simp
    linarith only [mul_nonneg hs0.le k]
  have tt := sum_le_sum (s:=I) fun i _ => t i
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,ht,sum_const,nsmul_eq_mul,hs',
    mul_one_div_cancel hs0.ne',sub_self,mul_zero,sub_zero,mul_one] at tt
  have qa : (1/(u+1))*(∑ i ∈ I, ρ i*q i)-1/s ≤ (v+1)/(s*u)*(δ/H) := by
    have eh : (1/(u+1))*((u+1)/s+δ/u)-1/s = (v+1)/(s*u)*(δ/target u v) := by
      unfold target
      rw [hs]
      field_simp
      ring
    refine le_trans (sub_le_sub (mul_le_mul_of_nonneg_left hqa
      (show 0 ≤ 1/(u+1) by positivity)) le_rfl) ?_
    rw [eh]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left hd hh (by linarith only [hδ,hd])) (by positivity)
  have lt : 0 < 1-s/(4*(u+1)) := lt_of_lt_of_le (by positivity) hf
  apply le_of_mul_le_mul_left _ lt
  rw [sum_add_distrib] at e1
  have d : δ/(v*H)=(1/v)*(δ/H) := by field_simp
  rw [d] at e1
  linarith only [tt,e1,qa,mul_le_mul_of_nonneg_right hf (div_nonneg hd hh.le)]

end
end B26.Color.ThreeSharp
