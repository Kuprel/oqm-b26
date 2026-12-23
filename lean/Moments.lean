import Alternating
import Traces
import ThreeJoin
import Fourteen
import ThreeReal
import Spectrum

/-! The largest ratio over three-particle cuts alone, and the moment
inequalities it satisfies in a basis diagonalizing the three-form. -/
namespace B26.Color
open Finset B26.Fock
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι]
variable {D : ℝ}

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

namespace ThreeSharp
variable {b c : ℕ} {x y : State ι}

lemma factor_three (b c : ℕ) : factor 3 (2*b+1) (2*c) = target b c := by
  rw [factor,show 3/2 = 1 by decide,show (2*b+1)/2 = b by omega,show 2*c/2 = c by omega,
    yang_single]
  rfl

/-- A counterexample attaining the largest ratio for three-particle cuts. -/
structure Top (b c : ℕ) (y x : State ι) (D : ℝ) : Prop extends Maximizes 3 (2*b+1) y x where
  dim : Fintype.card ι = 2*(b+c+1)+2
  large : 1 < D
  three : CutControl ι D 3
  sharp : Fock.sq (wedge y x) = D*target b c

namespace Top
variable (h : Top b c y x D)
include h

lemma dim' : Fintype.card ι = 3+(2*b+1)+2*c := by have := h.dim; omega

omit h in
omit [LinearOrder ι] [Fintype ι] in
lemma target_pos : 0 < target (b:ℝ) c := by unfold target; positivity

lemma positive : 0 < Fock.sq (wedge y x) := by
  rw [h.sharp]
  exact mul_pos (zero_lt_one.trans h.large) target_pos

lemma exceeds : target (b:ℝ) c < Fock.sq (wedge y x) := by
  rw [h.sharp]
  exact lt_mul_of_one_lt_left target_pos h.large

/-- The smaller known cases leave the range used by the scalar estimates. -/
lemma large_range : 3 ≤ b ∧ 2 ≤ c ∧ 6 ≤ b+c := by
  have hd := h.dim
  have he : Fintype.card ι = 2*(b+c+2) := by omega
  have bad (t : Triple ι 3 (2*b+1) (2*c)) : False := by
    have g := t y x h.dx h.dy
    rw [h.nx,h.ny,mul_one,mul_one] at g
    change _ ≤ factor 3 (2*b+1) (2*c) at g
    rw [factor_three] at g
    exact (not_lt_of_ge g) h.exceeds
  have conv (n : ℕ) (hn : n = b+2) (g : DensityBound ι (2*n) 3 (catalogue (b+c+2) n 3)) :
      Triple ι 3 (2*b+1) (2*c) := by
    have t := (triple_iff he (by omega) (by omega)).mp g
    rwa [show 2*n-3 = 2*b+1 by omega,show Fintype.card ι-2*n = 2*c by omega] at t
  refine ⟨?_,?_,?_⟩
  · by_contra! hb
    exact bad (conv (b+2) rfl (all_eight he (by omega) (by omega) (by omega)))
  · by_contra! hc
    exact bad (triple_known (by omega) he (by omega))
  · by_contra! hs
    exact bad (conv (b+2) rfl
      (sharp_through_fourteen (ι:=ι) (n:=b+2) (K:=3) he (by omega) (by omega) (by omega)).1)

lemma range : Range (b:ℝ) c := by
  obtain ⟨hb,hc,hs⟩ := h.large_range
  refine ⟨by exact_mod_cast hb,by exact_mod_cast hc,?_,?_⟩
  · rcases (show (c = 2 ∧ 4 ≤ b) ∨ 3 ≤ c by omega) with ⟨a,d⟩|a
    · exact Or.inl ⟨by exact_mod_cast a,by exact_mod_cast d⟩
    · exact Or.inr (by exact_mod_cast a)
  · rcases (show c ≤ b+1 ∨ b+2 ≤ c by omega) with a|a
    · exact Or.inl (by exact_mod_cast a)
    · exact Or.inr (by exact_mod_cast a)

/-- The required bound on degree two smaller. -/
lemma lower_bound : Bound ι 3 (2*b-1) (D*base b c) := by
  obtain ⟨hb,_,_⟩ := h.large_range
  have g := h.three (2*b-1) (2*c+2) (by have := h.dim; omega)
  have e : factor 3 (2*b-1) (2*c+2) = base b c := by
    obtain ⟨k,rfl⟩ : ∃ k, b = k+1 := ⟨b-1,by omega⟩
    rw [show 2*(k+1)-1 = 2*k+1 by omega,show 2*c+2 = 2*(c+1) by omega,factor_three]
    unfold target base
    push_cast
    ring_nf
  rwa [Scaled,e] at g

lemma same_bound : Bound ι 3 (2*b) (Fock.sq (wedge y x)) := by
  have g := (h.three (2*c+1) (2*b) (by have := h.dim; omega))
  have g' := (g.cycle (by have := h.dim; omega) (zero_le_one.trans h.large.le)).swap
  have k : factor 3 (2*b) (2*c+1) = target b c := by
    rw [factor,show 3/2 = 1 by decide,show 2*b/2 = b by omega,show (2*c+1)/2 = c by omega,
      yang_single]
    rfl
  rw [Scaled,k,← h.sharp] at g'
  exact g'

end Top

/-- The given orbitals are eigenvectors of the one-body matrix. -/
def Diagonal (y : State ι) : Prop := ∀ i j, i ≠ j → innerC (ann i y) (ann j y) = 0

/-- The occupation of one orbital. -/
def load (y : State ι) (i : ι) : ℝ := Fock.sq (ann i y)

lemma diagonal_moment (hy : Degree 3 y) (hd : Diagonal y) (t : State ι) :
    firstMoment y t = mean (load y) t := by
  have h := moment_trace hy t
  have e : tr t y = ((∑ i, load y i*Fock.sq (ann i t) : ℝ):ℂ) := by
    unfold tr
    push_cast
    refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · rw [innerC_self,innerC_self,mul_comm]; rfl
    · intro j _ hj
      rw [hd j i hj,mul_zero]
  rw [e,← mean_ann] at h
  exact_mod_cast h

/-- Pass to an orbital basis diagonalizing the three-form. -/
theorem Top.diagonal (h : Top b c y x D) :
    ∃ y' x' : State ι, Top b c y' x' D ∧ Diagonal y' := by
  obtain ⟨v,unit,complete,diag⟩ := diagonalize
    (fun i j => innerC (ann i y) (ann j y)) (fun i j => innerC_flip _ _)
  let U : Frame ι := ⟨v,unit,complete⟩
  have e : Fock.sq (wedge (U.view 3 y) (U.view (2*b+1) x)) = Fock.sq (wedge y x) := by
    rw [← U.view_wedge h.dx h.dy,U.view_sq (wedge_deg h.dx h.dy)]
  refine ⟨U.view 3 y,U.view (2*b+1) x,?_,?_⟩
  · refine ⟨⟨U.view_deg h.dx,U.view_deg h.dy,(U.view_sq h.dx).trans h.nx,
      (U.view_sq h.dy).trans h.ny,?_⟩,h.dim,h.large,h.three,e.trans h.sharp⟩
    rw [e]
    exact h.bound
  · intro i j hij
    rw [U.ann_view h.dx,U.ann_view h.dx,U.view_innerC (U.deg h.dx i) (U.deg h.dx j)]
    refine Eq.trans ?_ (diag i j hij)
    simp only [Frame.cut,annihilate,innerC_sum,innerC_sum',innerC_smul,innerC_smul',
      starRingEnd_self_apply,mul_sum]
    try rw [sum_comm]
    try exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- All first and second moment conclusions in the diagonal basis. -/
theorem Top.controls (h : Top b c y x D) (hd : Diagonal y) :
    base b c ≤ cutOverlap x y ∧
    16*(cutOverlap x y - ∑ i, load y i*Fock.sq (rightCut (ann i y) x)) ≤ 5*cutOverlap x y ∧
    0 ≤ zbase b c-firstMoment y (third x y) ∧
    zbase b c-firstMoment y (third x y) ≤ zbase b c/(2*b+1) ∧
    1+2/((b:ℝ)+c+1)-firstMoment y y <
      (1/coef b c-1)*(zbase b c-firstMoment y (third x y)) := by
  have r := h.range
  obtain ⟨hb3,hc2,_⟩ := h.large_range
  have hb := r.bpos
  have hc := r.cpos
  have hf := h.positive
  have dim := h.dim'
  have hD : 0 < D := zero_lt_one.trans h.large
  have card : (Fintype.card ι:ℝ) = 3+(2*b+1)+2*c := by rw [dim]; push_cast; ring
  have hm := h.toMaximizes
  have orth := hm.orthogonal hf (by decide)
  have ln (i : ι) : 0 ≤ load y i := sq_nn _
  have lsum : ∑ i, load y i = 3 := by
    have a := ann_trace h.dx
    rw [h.nx,mul_one] at a
    exact a.trans (by norm_num)
  have dh : Fintype.card ι = 2*b+1+3+2*c := by omega
  have hq : 0 < Fock.sq (wedge x y) := by rwa [hm.swapped_sq]
  have hz := (hm.swap.rotate dh hq).first_gain (r:=2*b+1) (by omega)
    (by rwa [hm.swap.third_sq dh]) (by omega)
  rw [hm.swap.third_sq dh,hm.swapped_sq] at hz
  have hx := hm.first_gain dim hf (by omega)
  have ht := hm.three_energy hf
  have hs := hm.split_three hf
  have sharp := h.sharp
  have DF : Fock.sq (wedge y x)/target b c = D := by
    rw [sharp,mul_div_cancel_right₀ _ (target_pos (b:=b) (c:=c)).ne']
  refine moment_control (E:=tripleEnergy y x) (R:=altEnergy y x) (Q:=returnEnergy y x)
    (X:=firstMoment y x) r h.exceeds ?_ ?_ ht ?_ rfl ?_ ?_ ?_ ?_ ?_ ?_
  · push_cast at hx
    linarith only [hx]
  · push_cast at hz
    linarith only [hz]
  · rw [self_three h.dx h.nx] at hs
    linarith only [hs]
  · have hE : 0 ≤ D*base b c := (mul_pos hD r.tpos).le
    have g := hm.centered_transfer dim hf (by decide) hE
      (by have := h.lower_bound; rwa [show 2*b-1 = 2*b+1-2 by omega] at this) (by omega)
      (Fock.sq (wedge y x)/((c:ℝ)+1))
    rw [hm.mixed,hs,ht] at g
    push_cast at g
    have coeff : ((b:ℝ)+1)*(c+1)*(D*base b c) = b*(c+2)*Fock.sq (wedge y x) := by
      rw [sharp]; unfold base target; field_simp
    have cg := center_scalar (S:=firstMoment y x + firstMoment y (third x y))
      (T:=Fock.sq (wedge y x)-1+firstMoment y x) hb hc.le hf coeff
    have e := cg (by linarith only [g])
    linarith only [e]
  · have g := weighted hm hf (by omega) ln lsum (w:=(c:ℝ)+2)
      (by rw [card]; push_cast; ring) (by positivity)
    simp only [← diagonal_moment h.dx hd] at g
    change (1-2/((c:ℝ)+2))*(tripleEnergy y x-_)+_ ≤ _ at g
    rw [ht] at g
    have k := mul_le_mul_of_nonneg_left g (show 0 ≤ ((c:ℝ)+2)/c by positivity)
    have e1 : ((c:ℝ)+2)/c*(1-2/((c:ℝ)+2)) = 1 := by field_simp; ring
    have e2 (X F : ℝ) : ((c:ℝ)+2)/c*(3*(X-2/((c:ℝ)+2)*(F-1+X))) = 3*(X-2*(F-1)/c) := by
      field_simp; ring
    rw [e2,mul_add,← mul_assoc,e1,one_mul,← mul_assoc] at k
    exact k
  · exact return_lower h.dx h.nx orth h.ny hd
  · have g := alternating_gain h.dx h.dy (by omega) orth (m:=(c:ℝ)+3)
      (by rw [card]; push_cast; ring) (by positivity)
    rw [return_sum h.dx h.nx orth] at g
    exact g
  · rw [DF]
    unfold returnEnergy cutOverlap
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    have g := h.lower_bound y (rightCut (ann i y) x) h.dx
      (rightCut_degree (ann_deg h.dx i) (by
        rw [show 2+(2*b-1) = 2*b+1 by omega]; exact h.dy))
    rwa [h.nx,mul_one] at g
  · intro c2
    have g := alternating_small h.dx h.nx h.dy (by omega) orth (w:=(c:ℝ)+2)
      (by rw [card]; push_cast; ring) (by positivity) h.same_bound
    rw [ht,c2] at g
    rw [c2]
    linarith only [g]

end ThreeSharp
end
end B26.Color
