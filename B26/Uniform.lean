import B26.Paired

/-! Exact attainment inside one sector. All vectors are left unnormalised. -/
namespace B26
noncomputable section
open Finset
variable {ι : Type*} [DecidableEq ι]

def flat (V : Finset ι) (a : ℕ) : Coeff ι :=
  fun t => if t ∈ V.powersetCard a then 1 else 0

lemma flat_sized (U V : Finset ι) (a s : ℕ) :
    Sized U s (2*a+s) (flat V a) := by
  intro t _ hn
  have h : t.card ≠ a := by omega
  simp [flat, mem_powersetCard,h]

lemma flat_mass {U V : Finset ι} (h : V ⊆ U) (a : ℕ) :
    mass U (flat V a) = (V.card.choose a : ℝ) := by
  have sub : V.powersetCard a ⊆ U.powerset := fun _ ht =>
    mem_powerset.mpr ((mem_powersetCard.mp ht).1.trans h)
  unfold mass energy mag
  rw [← sum_subset sub (by
    intro s _ hs
    simp [flat,hs])]
  calc
    _ = ∑ _ ∈ V.powersetCard a, (1:ℝ) :=
      sum_congr rfl (fun t ht => by simp [flat,ht])
    _ = _ := by simp

lemma flat_block {V : Finset ι} {a b c : ℕ} (he : V.card = a+b+c) :
    block V (flat V a) (flat V b) (flat V c) =
      (V.card.choose a : ℂ) * ((b+c).choose b : ℂ) := by
  unfold block
  have ha : V.powersetCard a ⊆ V.powerset :=
    fun _ hs => mem_powerset.mpr (mem_powersetCard.mp hs).1
  rw [← sum_subset ha (by
    intro s _ hs
    simp [flat,hs])]
  have es (s : Finset ι) (hs : s ∈ V.powersetCard a) :
      ∑ t ∈ (V \ s).powerset, flat V a s * flat V b t * flat V c ((V \ s) \ t) =
      ((b+c).choose b : ℂ) := by
    obtain ⟨hs',hc⟩ := mem_powersetCard.mp hs
    have hv : (V \ s).card = b+c := by rw [card_sdiff_of_subset hs']; omega
    have hb : (V \ s).powersetCard b ⊆ (V \ s).powerset :=
      fun _ ht => mem_powerset.mpr (mem_powersetCard.mp ht).1
    rw [← sum_subset hb (by
      intro t ht hn
      have hnt : t ∉ V.powersetCard b := fun e =>
        hn (mem_powersetCard.mpr ⟨mem_powerset.mp ht,(mem_powersetCard.mp e).2⟩)
      simp [flat,hnt])]
    calc
      _ = ∑ _ ∈ (V \ s).powersetCard b, (1:ℂ) := by
        refine sum_congr rfl fun t ht => ?_
        obtain ⟨ht',hd⟩ := mem_powersetCard.mp ht
        have et : t ∈ V.powersetCard b :=
          mem_powersetCard.mpr ⟨ht'.trans sdiff_subset,hd⟩
        have er : (V \ s) \ t ∈ V.powersetCard c := by
          refine mem_powersetCard.mpr ⟨sdiff_subset.trans sdiff_subset,?_⟩
          rw [card_sdiff_of_subset ht']; omega
        simp [flat,hs,et,er]
      _ = _ := by simp [hv]
  exact (sum_congr rfl es).trans (by simp)

lemma choose_as_fac {d a : ℕ} (h : a ≤ d) :
    (d.choose a : ℝ) = fac d / (fac a * fac (d-a)) := by
  have e := choose_fac a (d-a)
  rwa [Nat.add_sub_of_le h] at e

lemma sharp_identity {d a b c : ℕ} (he : d = a+b+c) :
    ((d.choose a : ℝ) * ((b+c).choose b : ℝ))^2 =
      yang a b c * (d.choose c : ℝ) * (d.choose a : ℝ) * (d.choose b : ℝ) := by
  rw [choose_as_fac (show a ≤ d by omega), choose_fac b c,
      choose_as_fac (show c ≤ d by omega), choose_as_fac (show b ≤ d by omega)]
  unfold yang
  rw [show d-a=b+c by omega,show d-c=a+b by omega,show d-b=a+c by omega, ← he]
  have ha := fac_pos a
  have hb := fac_pos b
  have hc := fac_pos c
  have hd := fac_pos d
  have hab := fac_pos (a+b)
  have hac := fac_pos (a+c)
  have hbc := fac_pos (b+c)
  field_simp

theorem flat_sharp {V : Finset ι} {a b c : ℕ} (he : V.card = a+b+c) :
    ‖block V (flat V a) (flat V b) (flat V c)‖ ^ 2 =
      yang a b c * (V.card.choose c : ℝ) * (V.card.choose a : ℝ) *
        (V.card.choose b : ℝ) := by
  rw [flat_block he, norm_mul]
  simpa using sharp_identity he
end
end B26
