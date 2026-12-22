import B26.FiveFamily
import B26.FiveToThree

/-!
# Odd cuts needed through a given particle count

For a ceiling of 2*l particles, the size-three estimate can be used
directly if 4*l ≤ 3*m+4. At m ≤ l+2 the full size-five argument also
applies, since every larger particle count has at most two holes.
Together these conditions cover all l ≤ 13.
-/

namespace B26.Fock
open B26.Color
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι] {m n l K : ℕ}

lemma three_to_ceiling (hd : Fintype.card ι = 2*m) (hn : n ≤ m) (hl : n ≤ l)
    (hc : 4*l ≤ 3*m+4 ∨ m ≤ l+2)
    (h : ∀ j, 5 ≤ j → j ≤ l → j ≤ m → DensityBound ι (2*j) 5 (catalogue m j 5))
    (hk : 3 ≤ 2*n) : DensityBound ι (2*n) 3 (catalogue m n 3) := by
  rcases hc with h₁ | h₂
  · exact three_prefix hd hn hk (by omega) (fun j hj hjn => h j hj (by omega) (by omega))
  apply (through_six_iff_five hd).mpr _ n 3 hn hk (by decide)
  intro j hj h5
  by_cases low : j ≤ 4
  · exact all_eight hd hj low h5
  by_cases high : l < j
  · exact (triple_iff hd hj h5).mpr (triple_known (by omega) hd (by omega))
  exact h j (by omega) (by omega) hj

/-- At every particle count choose just the odd cuts of size at least
five on the shorter side. -/
def InteriorCuts (ι : Type) [LinearOrder ι] [Fintype ι] (m l : ℕ) : Prop :=
  ∀ j k, j ≤ m → j ≤ l → 5 ≤ k → k ≤ j → k%2 = 1 →
    DensityBound ι (2*j) k (catalogue m j k)

theorem through_particles_iff (hd : Fintype.card ι = 2*m)
    (hc : 4*l ≤ 3*m+4 ∨ m ≤ l+2) :
    (∀ n K, n ≤ m → n ≤ l → K ≤ 2*n → DensityBound ι (2*n) K (catalogue m n K)) ↔
    InteriorCuts ι m l := by
  refine ⟨fun h j k hj hl _ hk _ => h j k hj hl (by omega), ?_⟩
  intro h n K hn hl hk
  have small (k : ℕ) (hkn : k ≤ n) (ho : k%2 = 1) :
      DensityBound ι (2*n) k (catalogue m n k) := by
    by_cases low : k ≤ 2
    · exact (triple_iff hd hn (by omega)).mpr (triple_low (by omega) hd low)
    by_cases high : 5 ≤ k
    · exact h n k hn hl high hkn ho
    obtain rfl : k = 3 := by omega
    exact three_to_ceiling hd hn hl hc
      (fun j h5 hj hm => h j 5 hm hj le_rfl h5 (by decide)) (by omega)
  have half (k : ℕ) (hkn : k ≤ n) :
      DensityBound ι (2*n) k (catalogue m n k) := by
    by_cases low : k ≤ 2
    · exact (triple_iff hd hn (by omega)).mpr (triple_low (by omega) hd low)
    by_cases ho : k%2=1
    · exact small k hkn ho
    obtain ⟨u,rfl⟩ : ∃ u, k = 2*u := ⟨k/2,by omega⟩
    exact density_step hd hn (by omega) (by omega) (small _ (by omega) (by omega))
  by_cases hK : K ≤ n
  · exact half K hK
  have h' := (triple_iff hd hn (by omega : 2*n-K ≤ 2*n)).mp (half (2*n-K) (by omega))
  rw [show 2*n-(2*n-K)=K by omega] at h'
  exact (triple_iff hd hn hk).mpr h'.swap

/-- The same equivalence in every even dimension for a ceiling of at most 26 particles. -/
theorem through_twenty_six_iff (hd : Fintype.card ι = 2*m) (hl : l ≤ 13) :
    (∀ n K, n ≤ m → n ≤ l → K ≤ 2*n → DensityBound ι (2*n) K (catalogue m n K)) ↔
    InteriorCuts ι m l :=
  through_particles_iff hd (by omega)

end
end B26.Fock

namespace B26.Color
open B26.Fock
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι] {m n l K : ℕ}

/-- An entire range of polynomial average inequalities, with holes varying. -/
def AverageFamily (b a : ℕ) : Prop :=
  ∀ c, 2 ≤ c → OrbitalAverage (2*b+1) (2*a+1) (2*c)

theorem cuts_of_averages (hd : Fintype.card ι = 2*m)
    (h : ∀ b a, 2 ≤ a → a ≤ b → a+b+1 ≤ l → AverageFamily b a) :
    InteriorCuts ι m l := by
  intro j k hj hl hk hkj ho
  apply (triple_iff hd hj (by omega : k ≤ 2*j)).mpr
  by_cases small : m ≤ j+1
  · exact triple_known (by omega) hd (by omega)
  let b := (2*j-k)/2
  let a := k/2
  let c := m-j
  have ea : 2*a+1 = k := by unfold a; omega
  have eb : 2*b+1 = 2*j-k := by unfold b; omega
  have ec : 2*c = Fintype.card ι - 2*j := by unfold c; omega
  have t := h b a (by omega) (by omega) (by omega) c (by omega)
  rw [ea,eb,ec] at t
  exact (t.triple (by omega)).swap

theorem through_families (hd : Fintype.card ι = 2*m)
    (hc : 4*l ≤ 3*m+4 ∨ m ≤ l+2)
    (h : ∀ b a, 2 ≤ a → a ≤ b → a+b+1 ≤ l → AverageFamily b a)
    (hn : n ≤ m) (hl : n ≤ l) (hk : K ≤ 2*n) :
    DensityBound ι (2*n) K (catalogue m n K) :=
  (through_particles_iff hd hc).mpr (cuts_of_averages hd h) n K hn hl hk

/-- Beyond the two families for ten and twelve particles there are exactly
two additional families at fourteen particles. -/
theorem fourteen_of_families (h55 : FiveFamily 2) (h75 : FiveFamily 3)
    (h95 : FiveFamily 4) (h77 : AverageFamily 3 3)
    (hd : Fintype.card ι = 2*m) (hn : n ≤ m) (hl : n ≤ 7) (hk : K ≤ 2*n) :
    DensityBound ι (2*n) K (catalogue m n K) := by
  refine through_families hd (by omega) ?_ hn hl hk
  intro b a ha hab hsum
  rcases (show a=2 ∨ a=3 by omega) with rfl|rfl
  · rcases (show b=2 ∨ b=3 ∨ b=4 by omega) with rfl|rfl|rfl
    · exact h55
    · exact h75
    exact h95
  obtain rfl : b=3 := by omega
  exact h77

end
end B26.Color
