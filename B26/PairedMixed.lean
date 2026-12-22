import B26.Reduced

/-! Attainment in the paired quadratic form and extension to statistical mixtures. -/
namespace B26
open Finset
noncomputable section
variable {ι : Type*} [DecidableEq ι]

/-- The paired state with the prescribed split sites attains the Rayleigh bound. -/
theorem reduced_attained {U D : Finset ι} {n K : ℕ}
    (hn : n ≤ U.card) (hk : K ≤ 2*n) (hd : D ⊆ U) (hs : D.card = K%2) :
    let z := flat (U \ D) (U.card-n)
    let X := singleSector U D (K/2)
    Sized U 0 (2*(U.card-n)) z ∧ ParticleNumber U K X ∧
    0 < mass U z ∧ 0 < testMass U X ∧
    reduced U X z = catalogue U.card n K * mass U z * testMass U X := by
  dsimp only
  obtain ⟨hz,hx,_,nz,nx,ny,he⟩ := yang_attained hn hk hd hs
  refine ⟨hz,hx,nz,nx,le_antisymm (paired_reduced hn hk hx hz) ?_⟩
  apply le_of_mul_le_mul_right _ ny
  rw [← he]
  exact cut_cs ..

/-- Weights are nonnegative and the weighted input has unit trace.
Individual input vectors need not be normalized. -/
theorem mixed_paired_reduced {U : Finset ι} {n K : ℕ} {X : Test ι}
    (hn : n ≤ U.card) (hk : K ≤ 2*n) (hx : ParticleNumber U K X)
    {α : Type*} (A : Finset α) (z : α → Coeff ι) (w : α → ℝ)
    (hz : ∀ i ∈ A, Sized U 0 (2*(U.card-n)) (z i))
    (hw : ∀ i ∈ A, 0 ≤ w i)
    (htr : ∑ i ∈ A, w i * mass U (z i) = 1) :
    ∑ i ∈ A, w i * reduced U X (z i) ≤ catalogue U.card n K * testMass U X := by
  calc
    _ ≤ ∑ i ∈ A, (catalogue U.card n K * testMass U X) * (w i * mass U (z i)) := by
      refine sum_le_sum fun i hi => ?_
      exact (mul_le_mul_of_nonneg_left (paired_reduced hn hk hx (hz i hi))
        (hw i hi)).trans_eq (by ring)
    _ = _ := by rw [← mul_sum,htr,mul_one]

end
end B26
