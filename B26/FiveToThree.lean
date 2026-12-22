import B26.NoThree

/-!
# The five-particle bounds imply all bounds through cut size six

Use the largest ratio only among triples containing the degree three.
A cut of five is sufficient to control the extra comparisons, irrespective
of the dimension and without any hypothesis at larger odd cut sizes.
-/
namespace B26.Color
open Finset B26.Fock
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι]
variable {m n p q r k K : ℕ} {D E : ℝ} {x y : State ι}

lemma CutControl.mono (h : CutControl ι D k) (hle : D ≤ E) : CutControl ι E k :=
  fun i j hd => (h i j hd).mono hle

lemma Scaled.switch (h : Scaled ι D p q r) (hd : Fintype.card ι = p+q+r) (hD : 0 ≤ D) :
    Scaled ι D p r q := (h.cycle hd hD).swap

/-- Increase the proposed multiplier only if some triple with this
specific degree requires it. In that event the new ratio is attained. -/
theorem best_cut (k : ℕ) (hD : 1 ≤ D) :
    ∃ E, D ≤ E ∧ CutControl ι E k ∧ (E = D ∨
      ∃ p r, Fintype.card ι = k+p+r ∧ ∃ x y : State ι, Maximizes k p x y ∧
        Fock.sq (wedge x y) = E * factor k p r) := by
  have chooseRatio (t : ℕ × ℕ) : ∃ R, D ≤ R ∧
      (Fintype.card ι = k+t.1+t.2 → Scaled ι R k t.1 t.2) ∧
      (R = D ∨ (Fintype.card ι = k+t.1+t.2 ∧
        ∃ x y : State ι, Maximizes k t.1 x y ∧ Fock.sq (wedge x y) = R * factor k t.1 t.2)) := by
    obtain ⟨p,r⟩ := t
    dsimp only
    by_cases h : Fintype.card ι = k+p+r → Scaled ι D k p r
    · exact ⟨D,le_rfl,h,Or.inl rfl⟩
    push Not at h
    obtain ⟨hd,hfail⟩ := h
    have fail : ∃ x y : State ι, Maximizes k p x y ∧
        D * factor k p r < Fock.sq (wedge x y) := by
      by_contra! hh
      exact hfail (reduce_max (mul_nonneg (zero_le_one.trans hD) (factor_pos ..).le)
        fun x y hx hy nx ny _ hm => hh x y ⟨hx,hy,nx,ny,hm⟩)
    obtain ⟨x,y,hm,hgt⟩ := fail
    let R := Fock.sq (wedge x y) / factor k p r
    have e : Fock.sq (wedge x y) = R * factor k p r :=
      (div_mul_cancel₀ _ (factor_pos ..).ne').symm
    refine ⟨R,((lt_div_iff₀ (factor_pos ..)).mpr hgt).le,?_,Or.inr ⟨hd,x,y,hm,e⟩⟩
    intro _
    rw [Scaled,← e]
    exact hm.bound
  choose R hR using chooseRatio
  let A := range (Fintype.card ι+1)
  have hn : (A ×ˢ A).Nonempty := ⟨(0,0),by simp [A]⟩
  obtain ⟨t,_,ht⟩ := exists_max_image (A ×ˢ A) R hn
  refine ⟨R t,(hR t).1,?_,?_⟩
  · intro p r hd
    exact ((hR (p,r)).2.1 hd).mono (ht _ (by simp [A];omega))
  · rcases (hR t).2.2 with e|⟨hd,x,y,h,g⟩
    · exact Or.inl e
    · exact Or.inr ⟨_,_,hd,x,y,h,g⟩

lemma ThreeTest.exclude_odd (he : Fintype.card ι = 2*m) (h : ThreeTest 3 p r x y D)
    (hp : p%2 = 1) : False := by
  have hd := h.dim
  by_cases low : p ≤ 2 ∨ r ≤ 2
  · have bound := triple_known (p:=3) (q:=p) (r:=r) hd he (by omega)
    have g := bound x y h.dx h.dy
    rw [h.nx,h.ny,mul_one,mul_one,h.sharp] at g
    exact (not_lt_of_ge g) (lt_mul_of_one_lt_left (factor_pos ..) h.large)
  obtain ⟨b,hb⟩ : ∃ b, p=2*b+1 := ⟨p/2,by omega⟩
  obtain ⟨c,hc⟩ : ∃ c, r=2*c := ⟨r/2,by omega⟩
  subst p r
  exact h.flip.exclude_three (by omega) (by omega)

/-- Every common upper multiplier for cut five, provided it is at
least one, also works for cut three in the same dimension. -/
theorem CutControl.three_of_five (he : Fintype.card ι = 2*m) (hD : 1 ≤ D)
    (h : CutControl ι D 5) : CutControl ι D 3 := by
  obtain ⟨E,hE,ht,hcase⟩ := best_cut (ι:=ι) 3 hD
  rcases hE.eq_or_lt with e|hgt
  · rwa [e]
  rcases hcase with e|⟨p,r,hd,x,y,ha,hf⟩
  · exact False.elim (hgt.ne e.symm)
  have g : ThreeTest 3 p r x y E := ⟨ha,hd,hD.trans_lt hgt,ht,h.mono hE,hf⟩
  exfalso
  by_cases hp : p%2=1
  · exact g.exclude_odd he hp
  exact g.flip.rotate.exclude_odd he (by omega)

/-- Convert a uniform family of odd physical cuts to the three-degree
formulation. One of the two remaining degrees must be odd. -/
theorem cut_iff (he : Fintype.card ι = 2*m) (hk : k%2 = 1) :
    CutControl ι 1 k ↔
    ∀ n, n ≤ m → k ≤ 2*n → DensityBound ι (2*n) k (catalogue m n k) := by
  constructor
  · intro h n hn hkn
    apply (triple_iff he hn hkn).mpr
    have g := h (2*n-k) (Fintype.card ι-2*n) (by omega)
    rwa [Scaled,one_mul] at g
  · intro h
    have odd (p r : ℕ) (hd : Fintype.card ι = k+p+r) (hp : p%2=1) :
        Scaled ι 1 k p r := by
      let n := (k+p)/2
      have e : 2*n=k+p := by unfold n; omega
      have hn : n ≤ m := by omega
      have hkn : k ≤ 2*n := by omega
      have g := (triple_iff he hn hkn).mp (h _ hn hkn)
      rw [show 2*n-k=p by omega,show Fintype.card ι-2*n=r by omega] at g
      rw [Scaled,one_mul]
      exact g
    intro p r hd
    by_cases hp : p%2=1
    · exact odd p r hd hp
    exact (odd r p (by omega) (by omega)).switch (by omega) zero_le_one
end
end B26.Color

namespace B26.Fock
open B26.Color
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι] {m n K : ℕ}

/-- In each even dimension the family of five-particle bounds alone
is equivalent to all bounds through cut size six. -/
theorem through_six_iff_five (hd : Fintype.card ι = 2*m) :
    (∀ n K, n ≤ m → K ≤ 2*n → K ≤ 6 → DensityBound ι (2*n) K (catalogue m n K)) ↔
    (∀ n, n ≤ m → 5 ≤ 2*n → DensityBound ι (2*n) 5 (catalogue m n 5)) := by
  refine ⟨fun h n hn hk => h n 5 hn hk (by decide),?_⟩
  intro h n K hn hk h6
  have h5 := (cut_iff hd (by decide : 5%2=1)).mpr h
  have h3 := (cut_iff hd (by decide : 3%2=1)).mp
    (CutControl.three_of_five hd le_rfl h5)
  rcases (show K ≤ 2 ∨ K = 3 ∨ K = 4 ∨ K = 5 ∨ K = 6 by omega) with hK|rfl|rfl|rfl|rfl
  · exact (triple_iff hd hn hk).mpr (triple_low (by omega) hd hK)
  · exact h3 n hn hk
  · exact density_step (k:=2) hd hn (by decide) (by omega) (h3 n hn (by omega))
  · exact h n hn hk
  · exact density_step (k:=3) hd hn (by decide) (by omega) (h n hn (by omega))

end
end B26.Fock
