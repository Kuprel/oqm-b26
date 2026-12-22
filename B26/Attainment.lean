import B26.Uniform

namespace B26
noncomputable section
open Finset
variable {ι : Type*} [DecidableEq ι]

/-- Force the sites D to split. Take opposite singleton choices on the two
sides of the cut, encoded by the same orientation label ∅. -/
def singleSector (U D : Finset ι) (a : ℕ) : Test ι :=
  fun S E => if S = D ∧ E = ∅ then flat (U \ D) a else 0

lemma single_number (U D : Finset ι) (a : ℕ) :
    ParticleNumber U (2*a+D.card) (singleSector U D a) := by
  intro S _ E _
  by_cases h : S = D ∧ E = ∅
  · rw [singleSector,if_pos h,h.1]
    exact flat_sized _ _ _ _
  · intro t _ _
    simp [singleSector,h]

lemma single_mass {U D : Finset ι} (hd : D ⊆ U) (a : ℕ) :
    testMass U (singleSector U D a) = ((U \ D).card.choose a : ℝ) := by
  unfold testMass
  rw [sum_eq_single_of_mem D (mem_powerset.mpr hd)]
  · rw [sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset D))]
    · simp only [singleSector, and_self, if_true]
      exact flat_mass Subset.rfl a
    · intro E _ hE
      simp [singleSector,hE,mass,energy,mag]
  · intro S _ hS
    simp [singleSector,hS,mass,energy,mag]

lemma single_cut {U D : Finset ι} (hd : D ⊆ U) (a b : ℕ) (z : Coeff ι) :
    pairedCut U (singleSector U D a) (singleSector U D b) z =
      block (U \ D) (flat (U \ D) a) (flat (U \ D) b) z := by
  unfold pairedCut
  rw [sum_eq_single_of_mem D (mem_powerset.mpr hd)]
  · rw [sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset D))]
    · simp [singleSector]
    · intro E _ hE
      simp [singleSector,hE,block]
  · intro S _ hS
    simp [singleSector,hS,block]

/-- Equality, with all three squared norms strictly positive. For even K set
D = ∅. For odd K choose any one site D. No limiting argument is used. -/
theorem yang_attained {U D : Finset ι} {n K : ℕ}
    (hn : n ≤ U.card) (hk : K ≤ 2*n) (hd : D ⊆ U) (hs : D.card = K%2) :
    let z := flat (U \ D) (U.card-n)
    let X := singleSector U D (K/2)
    let Y := singleSector U D ((2*n-K)/2)
    Sized U 0 (2*(U.card-n)) z ∧ ParticleNumber U K X ∧ ParticleNumber U (2*n-K) Y ∧
    0 < mass U z ∧ 0 < testMass U X ∧ 0 < testMass U Y ∧
    ‖pairedCut U X Y z‖^2 = catalogue U.card n K * mass U z * testMass U X * testMass U Y := by
  dsimp only
  have hv : (U \ D).card = K/2 + (2*n-K)/2 + (U.card-n) := by
    rw [card_sdiff_of_subset hd]; omega
  have hx := single_number U D (K/2)
  have hy := single_number U D ((2*n-K)/2)
  rw [show 2*(K/2)+D.card=K by omega] at hx
  rw [show 2*((2*n-K)/2)+D.card=2*n-K by omega] at hy
  refine ⟨flat_sized U (U \ D) (U.card-n) 0, hx, hy, ?_⟩
  rw [flat_mass sdiff_subset, single_mass hd, single_mass hd, single_cut hd,
      ← yang_catalogue hn hk, flat_sharp hv]
  refine ⟨?_,?_,?_,rfl⟩ <;> exact_mod_cast Nat.choose_pos (by omega)

end
end B26
