import Eighteen
import NineSevenBounds
import ElevenFiveBounds

/-!
# Every case in up to twenty orbitals

A possible failure in twenty orbitals has degrees (5,5,10), (7,5,8),
(7,7,6), (9,5,6), (9,7,4) or (11,5,4).
-/

namespace B26.Color
open B26.Fock
variable {ι : Type} [LinearOrder ι] [Fintype ι] {m n K : ℕ}

/-- Every admissible particle count and every cut in up to twenty orbitals. -/
theorem all_through_twenty (he : Fintype.card ι = 2*m)
    (hm : m ≤ 10) (hn : n ≤ m) (hk : K ≤ 2*n) :
    DensityBound ι (2*n) K (catalogue m n K) := by
  by_cases small : m ≤ 9
  · exact all_through_eighteen he small hn hk
  apply all_of_five he hn hk
  intro a b c ha hab hc x y D w
  have hd := w.dim
  rcases (show a = 2 ∧ b = 2 ∧ c = 5 ∨ a = 2 ∧ b = 3 ∧ c = 4 ∨ a = 3 ∧ b = 3 ∧ c = 3 ∨
      a = 2 ∧ b = 4 ∧ c = 3 ∨ a = 3 ∧ b = 4 ∧ c = 2 ∨ a = 2 ∧ b = 5 ∧ c = 2 by omega) with
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact worst_exclude w ((sharp_five_five 2).triple (by omega))
  · exact worst_exclude w ((sharp_five_seven 2).triple (by omega)).swap
  · exact worst_exclude w (sharp_seven_seven_six.triple (by omega))
  · exact worst_exclude w (sharp_nine_five_six.triple (by omega))
  · exact worst_exclude w (sharp_nine_seven_four.triple (by omega))
  · exact worst_exclude w (sharp_eleven_five_four.triple (by omega))

theorem sharp_through_twenty (he : Fintype.card ι = 2*m)
    (hm : m ≤ 10) (hn : n ≤ m) (hk : K ≤ 2*n) :
    DensityBound ι (2*n) K (catalogue m n K) ∧
    ∃ x z : State ι, Degree K x ∧ Degree (2*n) z ∧ 0 < Fock.sq x ∧ 0 < Fock.sq z ∧
      rayleigh x z = catalogue m n K * Fock.sq x * Fock.sq z :=
  ⟨all_through_twenty he hm hn hk, slater_attained he hn hk⟩

end B26.Color
