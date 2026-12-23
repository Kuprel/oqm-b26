import TwelveCheck
import TenParticles

/-!
# Twelve particles in every even dimension

One integer certificate covers all numbers of holes from four on. Fewer
holes follow from complementation. The step from the size-five bound to
all cuts of twelve particles is in ParticleRange.lean.
-/

namespace B26.Fock
open B26.Color
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι] {m n K : ℕ}

/-- The size-five bound for twelve particles. -/
theorem twelve_five (hd : Fintype.card ι = 2*m) (hn : 6 ≤ m) :
    DensityBound ι 12 5 (catalogue m 6 5) := by
  apply (triple_iff hd hn (by decide)).mpr
  by_cases small : m ≤ 7
  · exact triple_known (by omega) hd (by omega)
  have h := (sharp_five_seven (m-8)).triple (ι := ι) (by omega)
  rwa [show 2*6-5 = 7 by decide, show Fintype.card ι - 2*6 = 2*(m-8)+4 by omega]

/-- Up to twelve particles, in any even dimension and at every cut. -/
theorem all_twelve (hd : Fintype.card ι = 2*m) (hn : n ≤ m) (ht : n ≤ 6) (hk : K ≤ 2*n) :
    DensityBound ι (2*n) K (catalogue m n K) := by
  apply through_twelve_particles hd hn ht hk
  intro j hj hjn
  rcases (show j=5 ∨ j=6 by omega) with rfl|rfl
  · exact ten_five hd (by omega)
  exact twelve_five hd (by omega)

/-- The upper bound together with a nonzero attaining pair. -/
theorem sharp_twelve (hd : Fintype.card ι = 2*m) (hn : 6 ≤ m) (hk : K ≤ 12) :
    DensityBound ι 12 K (catalogue m 6 K) ∧
    ∃ x z : State ι, Degree K x ∧ Degree 12 z ∧ 0 < sq x ∧ 0 < sq z ∧
      rayleigh x z = catalogue m 6 K * sq x * sq z :=
  ⟨all_twelve hd hn le_rfl hk,slater_attained hd hn hk⟩

end
end B26.Fock
