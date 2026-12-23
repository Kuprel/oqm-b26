import SizeCheck
import Fourteen

/-!
# Ten particles in every even dimension

One integer certificate covers all numbers of holes from six on. Four
holes is the case of fourteen orbitals and fewer holes follow from
complementation. The step from the size-five bound to all cuts of ten
particles is in ParticleRange.lean.
-/

namespace B26.Fock
open B26.Color
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι] {m n K : ℕ}

/-- The size-five bound for ten particles. -/
theorem ten_five (hd : Fintype.card ι = 2*m) (hn : 5 ≤ m) :
    DensityBound ι 10 5 (catalogue m 5 5) := by
  apply (triple_iff hd hn (by decide)).mpr
  by_cases small : m ≤ 6
  · exact triple_known (by omega) hd (by omega)
  by_cases seven : m = 7
  · have h := average_five_four.sharp.triple (ι := ι) (by omega)
    rwa [show 2*5-5 = 5 by decide, show Fintype.card ι - 2*5 = 4 by omega]
  have h := (sharp_five_five (m-8)).triple (ι := ι) (by omega)
  rwa [show 2*5-5 = 5 by decide, show Fintype.card ι - 2*5 = 2*(m-8)+6 by omega]

/-- Up to ten particles, in any even dimension and at every cut. -/
theorem all_ten (hd : Fintype.card ι = 2*m) (hn : n ≤ m) (ht : n ≤ 5) (hk : K ≤ 2*n) :
    DensityBound ι (2*n) K (catalogue m n K) := by
  by_cases low : n ≤ 4
  · exact all_eight hd hn low hk
  obtain rfl : n = 5 := by omega
  exact (ten_particles_iff hd hn).mpr (ten_five hd hn) K hk

/-- The upper bound together with a nonzero attaining pair. -/
theorem sharp_ten (hd : Fintype.card ι = 2*m) (hn : 5 ≤ m) (hk : K ≤ 10) :
    DensityBound ι 10 K (catalogue m 5 K) ∧
    ∃ x z : State ι, Degree K x ∧ Degree 10 z ∧ 0 < sq x ∧ 0 < sq z ∧
      rayleigh x z = catalogue m 5 K * sq x * sq z :=
  ⟨all_ten hd hn le_rfl hk,slater_attained hd hn hk⟩

end
end B26.Fock
