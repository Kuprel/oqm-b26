import TwentyTwo
import NineSevenBounds
import CoupledBound
import ElevenFiveSixBound
import FourHoles

/-!
# All cases through 22 orbitals

The nine new cases with 22 orbitals, and the exact maximum for every particle
number and every cut through 22 orbitals. Two of the cases follow from the
bounds for ten and twelve particles. The other seven have their own certificates.
-/

namespace B26.Color
open B26.Fock

namespace TwentyTwo

variable {ι : Type} [LinearOrder ι] [Fintype ι] {x y : State ι} {D : ℝ}

lemma no_5512 (w : Worst 5 5 12 x y D) : False :=
  have hd := w.dim
  worst_exclude w ((sharp_five_five 3).triple (by omega))

lemma no_7510 (w : Worst 7 5 10 x y D) : False :=
  have hd := w.dim
  worst_exclude w ((sharp_five_seven 3).triple (by omega)).swap

lemma no_958 (w : Worst 9 5 8 x y D) : False :=
  have hd := w.dim
  worst_exclude w (sharp_nine_five_eight.triple (by omega))

lemma no_1156 (w : Worst 11 5 6 x y D) : False :=
  Coupled.ThirdEstimate.exclude (p := 11) (k := 4) (r := 6) (ElevenFiveSix.estimate w.dim)
    (by decide) (by decide) (by decide) w

lemma no_1354 (w : Worst 13 5 4 x y D) : False :=
  CoupledEstimate.exclude (Coupled.estimate w.dim) w

lemma no_778 (w : Worst 7 7 8 x y D) : False :=
  have hd := w.dim
  worst_exclude w (sharp_seven_seven_eight.triple (by omega))

lemma no_976 (w : Worst 9 7 6 x y D) : False :=
  have hd := w.dim
  worst_exclude w (sharp_nine_seven_six.triple (by omega))

lemma no_1174 (w : Worst 11 7 4 x y D) : False :=
  have hd := w.dim
  worst_exclude w (sharp_eleven_seven_four.triple (by omega))

lemma no_994 (w : Worst 9 9 4 x y D) : False :=
  have hd := w.dim
  worst_exclude w (sharp_nine_nine_four.triple (by omega))

theorem all_twenty_two {n K : ℕ}
    (he : Fintype.card ι = 22) (hn : n ≤ 11) (hk : K ≤ 2*n) :
    DensityBound ι (2*n) K (catalogue 11 n K) := by
  apply all_of_five (m := 11) he hn hk
  intro a b c ha hab hc x y D w
  have hd := w.dim
  rcases (show a=2 ∨ a=3 ∨ a=4 by omega) with rfl|rfl|rfl
  · rcases (show b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 by omega) with rfl|rfl|rfl|rfl|rfl
    · obtain rfl : c=6 := by omega
      exact no_5512 w
    · obtain rfl : c=5 := by omega
      exact no_7510 w
    · obtain rfl : c=4 := by omega
      exact no_958 w
    · obtain rfl : c=3 := by omega
      exact no_1156 w
    · obtain rfl : c=2 := by omega
      exact no_1354 w
  · rcases (show b=3 ∨ b=4 ∨ b=5 by omega) with rfl|rfl|rfl
    · obtain rfl : c=4 := by omega
      exact no_778 w
    · obtain rfl : c=3 := by omega
      exact no_976 w
    · obtain rfl : c=2 := by omega
      exact no_1174 w
  obtain ⟨rfl,rfl⟩ : b=4 ∧ c=2 := by omega
  exact no_994 w

end TwentyTwo

variable {ι : Type} [LinearOrder ι] [Fintype ι] {m n K : ℕ}

/-- Every admissible particle count and every cut in up to 22 orbitals. -/
theorem all_through_twenty_two (he : Fintype.card ι = 2*m)
    (hm : m ≤ 11) (hn : n ≤ m) (hk : K ≤ 2*n) :
    DensityBound ι (2*n) K (catalogue m n K) := by
  by_cases h : m ≤ 10
  · exact all_through_twenty he h hn hk
  obtain rfl : m = 11 := by omega
  exact TwentyTwo.all_twenty_two he hn hk

theorem sharp_through_twenty_two (he : Fintype.card ι = 2*m)
    (hm : m ≤ 11) (hn : n ≤ m) (hk : K ≤ 2*n) :
    DensityBound ι (2*n) K (catalogue m n K) ∧
    ∃ x z : State ι, Degree K x ∧ Degree (2*n) z ∧ 0 < Fock.sq x ∧ 0 < Fock.sq z ∧
      rayleigh x z = catalogue m n K * Fock.sq x * Fock.sq z :=
  ⟨all_through_twenty_two he hm hn hk, slater_attained he hn hk⟩

end B26.Color
