import TwelveParticles

/-!
# Every case in up to sixteen orbitals

A possible failure in sixteen orbitals has degrees (5,5,6) or (7,5,4).
These are the first cases of the bounds for ten and twelve particles.
-/

namespace B26.Color
open B26.Fock
variable {ι : Type} [LinearOrder ι] [Fintype ι] {m n K p q r : ℕ}

lemma worst_exclude {x y : State ι} {D : ℝ} (w : Worst p q r x y D)
    (h : Triple ι p q r) : False := by
  have g := h x y w.dx w.dy
  rw [w.nx,w.ny,mul_one,mul_one,w.sharp] at g
  exact (not_lt_of_ge g) (lt_mul_of_one_lt_left (yang_pos ..) w.large)

/-- Every admissible particle count and every cut in up to sixteen orbitals. -/
theorem all_through_sixteen (he : Fintype.card ι = 2*m)
    (hm : m ≤ 8) (hn : n ≤ m) (hk : K ≤ 2*n) :
    DensityBound ι (2*n) K (catalogue m n K) := by
  by_cases small : m ≤ 7
  · exact all_through_fourteen he small hn hk
  apply all_of_five he hn hk
  intro a b c ha hab hc x y D w
  have hd := w.dim
  rcases (show a = 2 ∧ b = 2 ∧ c = 3 ∨ a = 2 ∧ b = 3 ∧ c = 2 by omega) with
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact worst_exclude w ((sharp_five_five 0).triple (by omega))
  · exact worst_exclude w ((sharp_five_seven 0).triple (by omega)).swap

theorem sharp_through_sixteen (he : Fintype.card ι = 2*m)
    (hm : m ≤ 8) (hn : n ≤ m) (hk : K ≤ 2*n) :
    DensityBound ι (2*n) K (catalogue m n K) ∧
    ∃ x z : State ι, Degree K x ∧ Degree (2*n) z ∧ 0 < Fock.sq x ∧ 0 < Fock.sq z ∧
      rayleigh x z = catalogue m n K * Fock.sq x * Fock.sq z :=
  ⟨all_through_sixteen he hm hn hk, slater_attained he hn hk⟩

end B26.Color
