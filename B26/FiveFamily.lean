import B26.OrbitalDegree
import B26.ParticleRange

/-!
# Parametric five-particle tests

The coefficient identity needed for each family is an explicit hypothesis.
The separate arithmetic checker works with the cleared expression below.
-/
namespace B26.Color
open B26.Fock
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι] {b c m : ℕ}

lemma yang_pair (b c : ℕ) :
    yang b 2 c = ((b:ℝ)+1)*(b+2)*(c+1)*(c+2)/(2*(b+c+1)*(b+c+2)) := by
  unfold yang
  rw [show 2+c=c+2 by omega,show b+2+c=b+c+2 by omega]
  simp only [show (2:ℕ) = 1+1 by rfl, ← Nat.add_assoc, fac_succ,
    Nat.cast_add, Nat.cast_one, Nat.cast_zero, fac_zero]
  have hb := fac_pos b
  have hc := fac_pos c
  have hd := fac_pos (b+c)
  field_simp
  ring

/-- The sign of the polynomial expression verified by the family checker. -/
theorem five_average {p : ℕ} (hp : p/2=b)
    (h : ∀ P Q S g f, Shape p 5 (2*c) P Q S → Moments p P g → MergedMoments p P f →
      0 ≤ ((b:ℝ)+1)*(b+2)*(c+1)*(c+2)*average p g -
        2*(b+c+1)*(b+c+2)*average p f) : AverageBound p 5 (2*c) := by
  intro P Q S g f hs hg hf
  rw [hp,show 5/2=2 by decide,show 2*c/2=c by omega,yang_pair,div_mul_eq_mul_div]
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_comm (average p f)]
  exact sub_nonneg.mp (h P Q S g f hs hg hf)

def FiveFamily (b : ℕ) : Prop :=
  ∀ c : ℕ, 2 ≤ c → OrbitalAverage (2*b+1) 5 (2*c)

/-- Complementation covers zero and two holes without any averaged test. -/
theorem FiveFamily.bound (h : FiveFamily b)
    (hd : Fintype.card ι = 2*m) (hn : b+3 ≤ m) :
    DensityBound ι (2*(b+3)) 5 (catalogue m (b+3) 5) := by
  apply (triple_iff hd hn (by omega)).mpr
  let c := m-(b+3)
  rw [show 2*(b+3)-5=2*b+1 by omega,
    show Fintype.card ι - 2*(b+3)=2*c by unfold c; omega]
  by_cases hc : 2 ≤ c
  · exact ((h c hc).triple (by unfold c; omega)).swap
  exact triple_known (by unfold c; omega) hd (by omega)

end
end B26.Color

namespace B26.Fock
open B26.Color
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι] {m n K : ℕ}

theorem ten_of_five (h : FiveFamily 2) (hd : Fintype.card ι = 2*m) (hn : n ≤ m)
    (ht : n ≤ 5) (hk : K ≤ 2*n) : DensityBound ι (2*n) K (catalogue m n K) := by
  by_cases low : n ≤ 4
  · exact all_eight hd hn low hk
  obtain rfl : n = 5 := by omega
  exact (ten_particles_iff hd hn).mpr (h.bound hd hn) K hk

theorem sharp_ten_of_five (h : FiveFamily 2) (hd : Fintype.card ι = 2*m)
    (hn : 5 ≤ m) (hk : K ≤ 10) :
    DensityBound ι 10 K (catalogue m 5 K) ∧
    ∃ x z : State ι, Degree K x ∧ Degree 10 z ∧ 0 < sq x ∧ 0 < sq z ∧
      rayleigh x z = catalogue m 5 K * sq x * sq z :=
  ⟨ten_of_five h hd hn le_rfl hk,slater_attained hd hn hk⟩

theorem twelve_of_five (h : FiveFamily 2) (h' : FiveFamily 3)
    (hd : Fintype.card ι = 2*m) (hn : n ≤ m) (ht : n ≤ 6) (hk : K ≤ 2*n) :
    DensityBound ι (2*n) K (catalogue m n K) := by
  apply through_twelve_particles hd hn ht hk
  intro j hj hjn
  rcases (show j=5 ∨ j=6 by omega) with rfl|rfl
  · exact h.bound hd (by omega)
  exact h'.bound hd (by omega)

end
end B26.Fock
