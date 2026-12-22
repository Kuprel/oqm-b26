import B26.Fourteen

/-! The remaining hypotheses for the exact certificate check through twenty orbitals. -/
namespace B26.Color
open B26.Fock

structure TwelveAverages : Prop where
  a556 : OrbitalAverage 5 5 6
  a754 : OrbitalAverage 7 5 4
  a558 : OrbitalAverage 5 5 8
  a756 : OrbitalAverage 7 5 6
  a774 : OrbitalAverage 7 7 4
  a954 : OrbitalAverage 9 5 4
  a5510 : OrbitalAverage 5 5 10
  a758 : OrbitalAverage 7 5 8
  a776 : OrbitalAverage 7 7 6
  a956 : OrbitalAverage 9 5 6
  a974 : OrbitalAverage 9 7 4
  a1154 : OrbitalAverage 11 5 4

theorem through_twenty_of_averages {ι : Type} [LinearOrder ι] [Fintype ι] {m n K : ℕ}
    (A : TwelveAverages) (hd : Fintype.card ι = 2*m) (hm : m ≤ 10)
    (hn : n ≤ m) (hk : K ≤ 2*n) : DensityBound ι (2*n) K (catalogue m n K) := by
  by_cases small : m ≤ 9
  · exact through_eighteen_of_averages
      ⟨average_five_four.orbital,A.a556,A.a754,A.a558,A.a756,A.a774,A.a954⟩ hd small hn hk
  apply all_of_five hd hn hk
  intro a b c ha hab hc x y D w
  have hw := w.dim
  have cases : (a=2 ∧ b=2 ∧ c=5) ∨ (a=2 ∧ b=3 ∧ c=4) ∨ (a=3 ∧ b=3 ∧ c=3) ∨
      (a=2 ∧ b=4 ∧ c=3) ∨ (a=3 ∧ b=4 ∧ c=2) ∨ (a=2 ∧ b=5 ∧ c=2) := by omega
  rcases cases with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact A.a5510.exclude w
  · exact A.a758.exclude w
  · exact A.a776.exclude w
  · exact A.a956.exclude w
  · exact A.a974.exclude w
  · exact A.a1154.exclude w

end B26.Color
