import B26.Attainment

/-! The reduced matrix as a quadratic form. The conjugates of the row
coordinates, including the sector signs, are supplied as X. The sum of
squares runs over all complementary determinants. -/
namespace B26
noncomputable section
open Finset
open scoped ComplexConjugate
variable {ι : Type*} [DecidableEq ι]

def imageBlock (V : Finset ι) (x z : Coeff ι) (t : Finset ι) : ℂ :=
  ∑ s ∈ V.powerset, if t ⊆ V \ s then x s * z ((V \ s) \ t) else 0

def cutImage (U : Finset ι) (X : Test ι) (z : Coeff ι) : Test ι :=
  fun D E => imageBlock (U \ D) (X D E) z

def reduced (U : Finset ι) (X : Test ι) (z : Coeff ι) : ℝ := testMass U (cutImage U X z)

def dual (Y : Test ι) : Test ι := fun D E t => conj (Y D E t)

lemma image_sized {U V : Finset ι} {s k l c : ℕ} {x z : Coeff ι}
    (hsub : V ⊆ U) (he : 2*V.card + 2*s = k + l + 2*c)
    (hx : Sized V s k x) (hz : Sized U 0 (2*c) z) :
    Sized V s l (imageBlock V x z) := by
  intro t _ ht
  apply sum_eq_zero
  intro r hr
  have hr' := mem_powerset.mp hr
  split
  next h =>
    by_cases e : 2*r.card + s = k
    · have h1 := card_le_card h
      have h2 := card_le_card hr'
      rw [card_sdiff_of_subset hr'] at h1
      rw [hz _ (sdiff_subset.trans (sdiff_subset.trans hsub)) (by
        rw [card_sdiff_of_subset h,card_sdiff_of_subset hr']; omega), mul_zero]
    · rw [hx r hr' e,zero_mul]
  next => rfl

lemma dual_number {U : Finset ι} {k l c : ℕ} {X : Test ι} {z : Coeff ι}
    (he : 2*U.card = k+l+2*c) (hx : ParticleNumber U k X) (hz : Sized U 0 (2*c) z) :
    ParticleNumber U l (dual (cutImage U X z)) := by
  intro D hd E hE t ht htl
  unfold dual cutImage
  have h := card_le_card hd
  rw [image_sized (l := l) sdiff_subset (by rw [card_sdiff_of_subset hd]; omega)
    (hx D hd E hE) hz t ht htl, map_zero]

lemma block_contract (V : Finset ι) (x y z : Coeff ι) :
    block V x y z = ∑ t ∈ V.powerset, imageBlock V x z t * y t := by
  unfold block imageBlock
  simp only [sum_mul]
  rw [sum_comm (s := V.powerset) (t := V.powerset)]
  refine sum_congr rfl fun s _ => ?_
  have sub : (V \ s).powerset ⊆ V.powerset := powerset_mono.mpr sdiff_subset
  symm
  rw [← sum_subset sub (by
    intro t _ h
    rw [if_neg (fun e => h (mem_powerset.mpr e)),zero_mul])]
  refine sum_congr rfl fun t ht => ?_
  rw [if_pos (mem_powerset.mp ht)]
  ring

lemma dual_mass (U : Finset ι) (Y : Test ι) : testMass U (dual Y) = testMass U Y := by
  simp [testMass, dual, mass, energy, mag]

lemma cut_contract (U : Finset ι) (X : Test ι) (z : Coeff ι) :
    pairedCut U X (dual (cutImage U X z)) z = (reduced U X z : ℂ) := by
  simp [pairedCut, block_contract, dual, reduced, testMass, cutImage, mass, energy,
    mag, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma cut_cs (U : Finset ι) (X Y : Test ι) (z : Coeff ι) :
    ‖pairedCut U X Y z‖^2 ≤ reduced U X z * testMass U Y := by
  unfold pairedCut reduced testMass cutImage
  rw [← one_mul (∑ D ∈ U.powerset, ∑ E ∈ D.powerset, mass (U \ D)
    (imageBlock (U \ D) (X D E) z))]
  apply sum_bound _ _ _ _ zero_le_one
  · exact fun _ _ => sum_nonneg fun _ _ => mass_nn ..
  · exact fun _ _ => sum_nonneg fun _ _ => mass_nn ..
  intro D _
  apply sum_bound _ _ _ _ zero_le_one (fun _ _ => mass_nn ..) (fun _ _ => mass_nn ..)
  intro E _
  rw [block_contract]
  unfold mass energy mag
  apply sum_bound _ _ _ _ zero_le_one (fun _ _ => sq_nonneg _) (fun _ _ => sq_nonneg _)
  intro t _
  simp [mul_pow]

theorem paired_reduced {U : Finset ι} {n K : ℕ} {X : Test ι} {z : Coeff ι}
    (hn : n ≤ U.card) (hk : K ≤ 2*n)
    (hx : ParticleNumber U K X) (hz : Sized U 0 (2*(U.card-n)) z) :
    reduced U X z ≤ catalogue U.card n K * mass U z * testMass U X := by
  have H := paired_yang hn hk hx (dual_number (by omega) hx hz) hz
  rw [cut_contract,dual_mass,Complex.norm_real,Real.norm_eq_abs,sq_abs,sq] at H
  change reduced U X z * reduced U X z ≤ _ * reduced U X z at H
  have hr : 0 ≤ reduced U X z := sum_nonneg fun _ _ => sum_nonneg fun _ _ => mass_nn ..
  rcases hr.eq_or_lt with e|h
  · rw [← e, ← yang_catalogue hn hk]
    exact mul_nonneg (mul_nonneg (yang_pos ..).le (mass_nn ..))
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => mass_nn ..)
  exact le_of_mul_le_mul_right H h

end
end B26
