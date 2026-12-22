import B26.Eight

/-!
A version for bounded particle numbers.  Up to the sign change of the
three-form estimate the proof never needs to increase the total number
of particles.  In particular ten particles reduce to one middle cut.
-/
namespace B26.Color
open B26.Fock
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι] {b c m n : ℕ}

theorem three_step (hd : Fintype.card ι = 3+(2*b+1)+2*c)
    (hb : 1 ≤ b) (hle : b ≤ 3*c+2)
    (h5 : Triple ι 5 (2*b+1-2) (2*c)) (h3 : Triple ι 3 (2*b+1-2) (2*c+2)) :
    Triple ι 3 (2*b+1) (2*c) := by
  apply reduce_max (factor_pos 3 (2*b+1) (2*c)).le
  intro y x hy hx ny nx hf hm
  let h : Maximizes 3 (2*b+1) y x := ⟨hy,hx,ny,nx,hm⟩
  by_contra! hgt
  let D := Fock.sq (wedge y x) / factor 3 (2*b+1) (2*c)
  have hD : 1 < D := (one_lt_div (factor_pos ..)).mpr hgt
  have e : Fock.sq (wedge y x) = D * factor 3 (2*b+1) (2*c) :=
    (div_mul_cancel₀ _ (factor_pos ..).ne').symm
  have s : Scaled ι D (2*b+1-2) (2*c) 5 := by
    apply Scaled.mono _ hD.le
    rw [Scaled,one_mul]
    exact (h5.cycle (by omega)).cycle (by omega)
  have t : Scaled ι D 3 (2*b+1-2) (2*c+2) := by
    apply Scaled.mono _ hD.le
    rw [Scaled,one_mul]
    exact h3
  exact (not_lt_of_ge (h.three_local hd hb hle hf (zero_lt_one.trans hD) e s t)) hgt

/-- For N = 2n and 2m orbitals, 4n ≤ 3m+4 means that the
coefficient in the three-particle estimate is still nonnegative. -/
theorem three_prefix (hd : Fintype.card ι = 2*m) (hn : n ≤ m) (hk : 3 ≤ 2*n)
    (hle : 4*n ≤ 3*m+4)
    (h : ∀ j, 5 ≤ j → j ≤ n → DensityBound ι (2*j) 5 (catalogue m j 5)) :
    DensityBound ι (2*n) 3 (catalogue m n 3) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hl : n+1 ≤ 4
    · exact all_eight hd hn hl hk
    have h5 := (triple_iff hd hn (by omega : 5 ≤ 2*(n+1))).mp
      (h (n+1) (by omega) le_rfl)
    have h3 := (triple_iff hd (by omega : n ≤ m) (by omega : 3 ≤ 2*n)).mp
      (ih (by omega) (by omega) (by omega) (fun j hj hjn => h j hj (by omega)))
    apply (triple_iff hd hn hk).mpr
    let b := n-1
    let c := m-(n+1)
    have eb : 2*(n+1)-3 = 2*b+1 := by unfold b; omega
    have ec : Fintype.card ι - 2*(n+1) = 2*c := by unfold c; omega
    rw [eb,ec]
    apply three_step (by omega) (by omega) (by omega)
    · rwa [show 2*b+1-2=2*(n+1)-5 by omega,← ec]
    · rwa [show 2*b+1-2=2*n-3 by omega,show 2*c+2=Fintype.card ι-2*n by omega]

end
end B26.Color

namespace B26.Fock
open B26.Color
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι] {m n K : ℕ}

/-- In the range with at most twelve particles, a cut or its
complement has size at most six. -/
theorem through_twelve_particles (hd : Fintype.card ι = 2*m) (hn : n ≤ m) (ht : n ≤ 6)
    (hk : K ≤ 2*n)
    (h : ∀ j, 5 ≤ j → j ≤ n → DensityBound ι (2*j) 5 (catalogue m j 5)) :
    DensityBound ι (2*n) K (catalogue m n K) := by
  by_cases small : n ≤ 4
  · exact all_eight hd hn small hk
  by_cases near : m ≤ n+1
  · exact (triple_iff hd hn hk).mpr (triple_known (by omega) hd (by omega))
  have three := three_prefix hd hn (by omega) (by omega) h
  have five := h n (by omega) le_rfl
  have half (k : ℕ) (h6 : k ≤ 6) : DensityBound ι (2*n) k (catalogue m n k) := by
    rcases (show k ≤ 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 by omega) with low|rfl|rfl|rfl|rfl
    · exact (triple_iff hd hn (by omega)).mpr (triple_low (by omega) hd low)
    · exact three
    · exact density_step (k:=2) hd hn (by decide) (by omega) three
    · exact five
    · exact density_step (k:=3) hd hn (by decide) (by omega) five
  rcases le_total K 6 with hK|hK
  · exact half K hK
  have t := (triple_iff hd hn (by omega : 2*n-K ≤ 2*n)).mp (half (2*n-K) (by omega))
  rw [show 2*n-(2*n-K)=K by omega] at t
  exact (triple_iff hd hn hk).mpr t.swap

/-- The middle cut alone suffices for every cut of ten fermions in
any even dimension. -/
theorem ten_particles_iff (hd : Fintype.card ι = 2*m) (hm : 5 ≤ m) :
    (∀ K, K ≤ 10 → DensityBound ι 10 K (catalogue m 5 K)) ↔
      DensityBound ι 10 5 (catalogue m 5 5) := by
  refine ⟨fun h => h 5 (by decide),?_⟩
  intro h K hk
  apply through_twelve_particles hd hm (by decide) hk
  intro j hj hle
  rwa [le_antisymm hle hj]

end
end B26.Fock

namespace B26.Fock
open B26.Color
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι] {m : ℕ}

/-- Through sixteen orbitals all nontrivial five-particle bounds
occur at ten or twelve particles. -/
theorem through_sixteen_iff (hd : Fintype.card ι = 2*m) (hm : m ≤ 8) :
    (∀ n K : ℕ, n ≤ m → K ≤ 2*n → DensityBound ι (2*n) K (catalogue m n K)) ↔
    (∀ j : ℕ, 5 ≤ j → j+2 ≤ m → DensityBound ι (2*j) 5 (catalogue m j 5)) := by
  refine ⟨fun h j hj hjm => h j 5 (by omega) (by omega),?_⟩
  intro h n K hn hk
  by_cases near : m ≤ n+1
  · exact (triple_iff hd hn hk).mpr (triple_known (by omega) hd (by omega))
  exact through_twelve_particles hd hn (by omega) hk fun j hj hjn => h j hj (by omega)

/-- The first dimension left by the eight-particle theorem. -/
theorem fourteen_iff (hd : Fintype.card ι = 14) :
    (∀ n K : ℕ, n ≤ 7 → K ≤ 2*n → DensityBound ι (2*n) K (catalogue 7 n K)) ↔
      DensityBound ι 10 5 (12/5) := by
  have hc : catalogue 7 5 5 = 12/5 := by norm_num [catalogue, Nat.choose]
  rw [through_sixteen_iff (m:=7) hd (by decide),← hc]
  refine ⟨fun h => h 5 le_rfl le_rfl,?_⟩
  intro h j hj hjm
  rwa [show j=5 by omega]

/-- In sixteen orbitals the two remaining values are the middle
odd cut of ten particles and cut five of twelve particles. -/
theorem sixteen_iff (hd : Fintype.card ι = 16) :
    (∀ n K : ℕ, n ≤ 8 → K ≤ 2*n → DensityBound ι (2*n) K (catalogue 8 n K)) ↔
      DensityBound ι 10 5 (20/7) ∧ DensityBound ι 12 5 (20/7) := by
  have hc : catalogue 8 5 5 = 20/7 := by norm_num [catalogue, Nat.choose]
  have hc' : catalogue 8 6 5 = 20/7 := by norm_num [catalogue, Nat.choose]
  rw [through_sixteen_iff (m:=8) hd le_rfl]
  constructor
  · intro h
    exact ⟨hc ▸ h 5 le_rfl (by decide),hc' ▸ h 6 (by decide) le_rfl⟩
  rintro ⟨h10,h12⟩ j hj hjm
  rcases (show j=5 ∨ j=6 by omega) with rfl|rfl
  · rw [hc]; exact h10
  · rw [hc']; exact h12

end
end B26.Fock
