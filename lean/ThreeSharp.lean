import Occupied

/-!
# The sharp three-particle bound

Every fermionic state with an even number of particles in an even number of
orbitals satisfies the conjectured bound for its three-particle reduced
density matrix. The four-particle bound follows by averaging. Particle
exchange gives the same bounds for the complementary cuts.
-/
namespace B26.Color.ThreeSharp
open Finset B26.Fock
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι] {m : ℕ}

/-- The conjectured constant bounds every product with a three-form when the
dimension is even. -/
theorem control (he : Fintype.card ι = 2*m) : CutControl ι 1 3 := by
  obtain ⟨E,hE,ht,hcase⟩ := best_cut (ι:=ι) 3 (le_refl (1:ℝ))
  rcases hE.eq_or_lt with e|hgt
  · rwa [e]
  rcases hcase with e|⟨p,r,hd,y,x,ha,hf⟩
  · exact absurd e.symm hgt.ne
  exfalso
  have top {b c : ℕ} {y x : State ι} (h : Top b c y x E) : False := by
    obtain ⟨y',x',h',d⟩ := h.diagonal
    exact h'.contra d
  by_cases hp : p%2 = 1
  · obtain ⟨b,rfl⟩ : ∃ b, p = 2*b+1 := ⟨p/2,by omega⟩
    obtain ⟨c,rfl⟩ : ∃ c, r = 2*c := ⟨r/2,by omega⟩
    exact top (b:=b) (c:=c) ⟨ha,by omega,hgt,ht,by rw [hf,factor_three]⟩
  · obtain ⟨c,rfl⟩ : ∃ c, p = 2*c := ⟨p/2,by omega⟩
    obtain ⟨b,rfl⟩ : ∃ b, r = 2*b+1 := ⟨r/2,by omega⟩
    have pos : 0 < Fock.sq (wedge y x) := by
      rw [hf]; exact mul_pos (zero_lt_one.trans hgt) (factor_pos ..)
    have dh : Fintype.card ι = 2*c+3+(2*b+1) := by omega
    have g := ha.swap.rotate dh (by rwa [ha.swapped_sq])
    refine top (b:=b) (c:=c) ⟨g,by omega,hgt,ht,?_⟩
    rw [ha.swap.third_sq dh,ha.swapped_sq,hf,factor,show 3/2 = 1 by decide,
      show 2*c/2 = c by omega,show (2*b+1)/2 = b by omega,yang_single]
    unfold target
    ring_nf

end
end B26.Color.ThreeSharp

namespace B26.Fock
open B26.Color
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι] {m n K : ℕ}

/-- The sharp bound for every three-particle reduced density matrix. -/
theorem three_sharp (he : Fintype.card ι = 2*m) (hn : n ≤ m) (hk : 3 ≤ 2*n) :
    DensityBound ι (2*n) 3 (catalogue m n 3) := by
  apply (triple_iff he hn hk).mpr
  have g := ThreeSharp.control he (2*n-3) (Fintype.card ι-2*n) (by omega)
  rwa [Scaled,one_mul] at g

/-- All cuts with at most four particles on one side. -/
theorem through_four (he : Fintype.card ι = 2*m) (hn : n ≤ m) (hk : K ≤ 2*n)
    (h : K ≤ 4 ∨ 2*n-K ≤ 4) : DensityBound ι (2*n) K (catalogue m n K) := by
  have small (k : ℕ) (hk : k ≤ 2*n) (h : k ≤ 4) :
      DensityBound ι (2*n) k (catalogue m n k) := by
    rcases (show k ≤ 2 ∨ k = 3 ∨ k = 4 by omega) with a|rfl|rfl
    · exact (triple_iff he hn hk).mpr (triple_low (by omega) he a)
    · exact three_sharp he hn hk
    · exact density_step (k:=2) he hn (by decide) (by omega) (three_sharp he hn (by omega))
  rcases h with h|h
  · exact small K hk h
  · have t := (triple_iff he hn (Nat.sub_le _ _)).mp (small (2*n-K) (Nat.sub_le _ _) h)
    rw [Nat.sub_sub_self hk] at t
    exact (triple_iff he hn hk).mpr t.swap

/-- The upper bound together with a nonzero attaining pair. -/
theorem sharp_through_four (he : Fintype.card ι = 2*m) (hn : n ≤ m) (hk : K ≤ 2*n)
    (h : K ≤ 4 ∨ 2*n-K ≤ 4) :
    DensityBound ι (2*n) K (catalogue m n K) ∧
    ∃ x z : State ι, Degree K x ∧ Degree (2*n) z ∧ 0 < sq x ∧ 0 < sq z ∧
      rayleigh x z = catalogue m n K * sq x * sq z :=
  ⟨through_four he hn hk h,slater_attained he hn hk⟩

end
end B26.Fock
