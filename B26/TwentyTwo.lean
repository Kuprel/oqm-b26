import B26.Twenty
import B26.Coupled

/-!
# Reduction through 22 orbitals

Eight ordinary averages and a coupled estimate cover the new dimension.
The latter uses two comparisons with the same four-particle contraction.
The external coefficient checks are explicit hypotheses here.
-/
namespace B26.Color
open B26.Fock
noncomputable section

namespace TwentyTwo

variable {ι : Type} [LinearOrder ι] [Fintype ι]

abbrev CoupledEstimate (ι : Type) [LinearOrder ι] [Fintype ι] : Prop :=
  Coupled.Estimate ι 13 4 4 (1/2)

lemma target : factor 5 13 4 = 56/15 := by
  norm_num [factor, yang, fac, Nat.factorial]

/-- The precise two expressions used in the rational coefficient check. -/
theorem slacks (x y : State ι) :
    Coupled.selfSlack 13 4 4 x y = 5 / (56/15) * selfEnergy y - cutOverlap x y ∧
    Coupled.centerSlack 13 4 4 (1/2) x y =
      5 / (56/15) * (cutOverlap (wedge y x) y / Fock.sq (wedge y x)
        - 11/4 * Fock.sq (wedge y x)) - cutOverlap x y / 4 := by
  norm_num [Coupled.selfSlack, Coupled.centerSlack, factor, yang, fac, Nat.factorial]
  ring

theorem CoupledEstimate.exclude {x y : State ι} {D : ℝ}
    (hc : CoupledEstimate ι) (h : Worst 13 5 4 x y D) : False :=
  Coupled.Estimate.exclude hc (by decide) (by decide) h

structure Averages : Prop where
  a5512 : OrbitalAverage 5 5 12
  a7510 : OrbitalAverage 7 5 10
  a958 : OrbitalAverage 9 5 8
  a1156 : OrbitalAverage 11 5 6
  a778 : OrbitalAverage 7 7 8
  a976 : OrbitalAverage 9 7 6
  a1174 : OrbitalAverage 11 7 4
  a994 : OrbitalAverage 9 9 4

/-- For exactly 22 orbitals the reduction uses just the nine new cases. -/
theorem all_of_certificates {n K : ℕ} (A : Averages) (B : CoupledEstimate ι)
    (he : Fintype.card ι = 22) (hn : n ≤ 11) (hk : K ≤ 2*n) :
    DensityBound ι (2*n) K (catalogue 11 n K) := by
  apply all_of_five (m := 11) he hn hk
  intro a b c ha hab hc x y D h
  have hd := h.dim
  rcases (show a=2 ∨ a=3 ∨ a=4 by omega) with rfl|rfl|rfl
  · rcases (show b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 by omega) with rfl|rfl|rfl|rfl|rfl
    · obtain rfl : c=6 := by omega
      exact A.a5512.exclude h
    · obtain rfl : c=5 := by omega
      exact A.a7510.exclude h
    · obtain rfl : c=4 := by omega
      exact A.a958.exclude h
    · obtain rfl : c=3 := by omega
      exact A.a1156.exclude h
    · obtain rfl : c=2 := by omega
      exact B.exclude h
  · rcases (show b=3 ∨ b=4 ∨ b=5 by omega) with rfl|rfl|rfl
    · obtain rfl : c=4 := by omega
      exact A.a778.exclude h
    · obtain rfl : c=3 := by omega
      exact A.a976.exclude h
    · obtain rfl : c=2 := by omega
      exact A.a1174.exclude h
  obtain ⟨rfl,rfl⟩ : b=4 ∧ c=2 := by omega
  exact A.a994.exclude h

theorem sharp_through_twenty_two {m n K : ℕ} (prev : TwelveAverages)
    (A : Averages) (B : Fintype.card ι = 22 → CoupledEstimate ι)
    (he : Fintype.card ι = 2*m) (hm : m ≤ 11) (hn : n ≤ m) (hk : K ≤ 2*n) :
    DensityBound ι (2*n) K (catalogue m n K) ∧
    ∃ x z : State ι, Degree K x ∧ Degree (2*n) z ∧ 0 < Fock.sq x ∧ 0 < Fock.sq z ∧
      rayleigh x z = catalogue m n K * Fock.sq x * Fock.sq z := by
  refine ⟨?_, slater_attained he hn hk⟩
  by_cases h : m ≤ 10
  · exact through_twenty_of_averages prev he h hn hk
  obtain rfl : m = 11 := by omega
  exact all_of_certificates A (B he) he hn hk

end TwentyTwo
end
end B26.Color
