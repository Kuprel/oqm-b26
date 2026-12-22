import B26.ShortSlope

/-! A necessary inequality on one ordered pair.
The differentiated input has the largest of the three degrees. -/
namespace B26.Color.Slope
open Finset B26.Fock
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι]
variable {p q r m n K : ℕ} {x y z : State ι} {a b c D : ℝ}

def united (x y z : State ι) : Prop :=
  ∀ i j, oneBody x i j + oneBody y i j + oneBody z i j = if i=j then 1 else 0

lemma united.flip (h : united x y z) : united x z y := by
  intro i j
  rw [add_right_comm, h]

lemma united.turn (h : united x y z) : united z x y := by
  intro i j
  rw [add_assoc, add_comm (oneBody z _ _), h]

lemma body_row (z : State ι) (i : ι) :
    ∑ j, ‖(if i=j then (1 : ℂ) else 0) - oneBody z i j‖^2 =
      1 - 2*Fock.sq (ann i z) + ∑ j, ‖oneBody z i j‖^2 := by
  rw [← sub_eq_iff_eq_add, ← sum_sub_distrib,sum_eq_single_of_mem i (mem_univ _)]
  · simp only [ite_true,oneBody,innerC_self,Complex.sq_norm,Complex.normSq_apply,
      Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  · intro j _ hj
    simp [Ne.symm hj]

lemma united.pair (u : united x y z) (hd : Fintype.card ι = p+q+r)
    (dz : Degree r z) (nz : Fock.sq z = 1) :
    ∑ i, ∑ j, ‖oneBody x i j + oneBody y i j‖^2 =
      (p:ℝ) + q - r + purity z := by
  have e (i j : ι) := eq_sub_of_add_eq (u i j)
  simp_rw [e,body_row]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,ann_trace dz,nz,sum_const,card_univ,hd,
    nsmul_eq_mul,Nat.cast_add,Nat.cast_add,purity]
  ring

lemma diff_pair (a b : ℝ) (X Y : ℂ) :
    diff a b X Y = b*(a+b)*‖X‖^2 + a*(a+b)*‖Y‖^2 - a*b*‖X+Y‖^2 := by
  simp only [diff,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

lemma united.expand (u : united x y z) (hd : Fintype.card ι = p+q+r)
    (dz : Degree r z) (nz : Fock.sq z = 1) (a b : ℝ) :
    delta a b x y = b*(a+b)*purity x + a*(a+b)*purity y -
      a*b*((p:ℝ) + q - r + purity z) := by
  rw [← u.pair hd dz nz]
  simp only [delta,purity,diff_pair,mul_sum,← sum_sub_distrib,← sum_add_distrib]

def allowance (p q : ℕ) (a b c : ℝ) (x y : State ι) :=
  (a+c)*(a*p+b*purity x) - a^2*(q-purity y)

def lowerLoss (q r : ℕ) (a b c : ℝ) (y z : State ι) : Prop :=
  c*(a+b)*((q:ℝ)-purity y) ≤ b*(a+c)*((r:ℝ)-purity z)

theorem edge (h : Worst p q r x y D) (u : united x y z)
    (dz : Degree r z) (nz : Fock.sq z = 1)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (he : lowerLoss q r a b c y z) :
    Fock.sq (wedge x y) * allowance p q a b c x y ≤ (a+b)*(a+c)*speed x y := by
  have t := estimate h.toMaximizes ha hb
  rw [u.expand h.dim dz nz] at t
  apply le_of_mul_le_mul_left _ (show 0 < a+b by positivity)
  unfold lowerLoss at he
  unfold allowance
  have hp := h.positive
  linear_combination (a+c)*t + a*Fock.sq (wedge x y)*he

lemma allowance_pos (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hp : 0 < p) (hq : q ≤ p) (x y : State ι) :
    0 < allowance p q a b c x y := by
  have g : (q:ℝ) ≤ p := by exact_mod_cast hq
  have P (t : State ι) : 0 ≤ purity t :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  rw [allowance,show (a+c)*(a*p+b*purity x)-a^2*(q-purity y) =
    (a+c)*b*purity x + a^2*((p:ℝ)-q+purity y) + c*a*p by ring]
  exact add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg (by positivity) (P x))
    (mul_nonneg (sq_nonneg _) (add_nonneg (sub_nonneg.mpr g) (P y)))) (by positivity)
end
end B26.Color.Slope

namespace B26.Color.Slope
open Finset B26.Fock
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι]
variable {p q r m n K : ℕ} {x y z : State ι} {a b c D : ℝ}

def half (p : ℕ) : ℝ := ((p/2:ℕ) : ℝ)

def edgeBound (p q r : ℕ) (x y : State ι) : Prop :=
  (half p + half q)*(half p + half r)*speed x y ≤
     factor p q r * allowance p q (half p) (half q) (half r) x y

lemma edge_failure (hpq : q ≤ p) (hq : 4 ≤ q) (hr : 4 ≤ r)
    (h : Worst p q r x y D) (u : united x y z)
    (dz : Degree r z) (nz : Fock.sq z = 1)
    (he : lowerLoss q r (half p) (half q) (half r) y z) :
    ¬ edgeBound p q r x y := by
  have ha : 0 < half p := Nat.cast_pos.mpr (by omega)
  have hb : 0 < half q := Nat.cast_pos.mpr (by omega)
  have hc : 0 < half r := Nat.cast_pos.mpr (by omega)
  have hl : factor p q r < Fock.sq (wedge x y) := by
    rw [h.sharp]
    exact lt_mul_of_one_lt_left (factor_pos ..) h.large
  have h' := mul_lt_mul_of_pos_right hl
    (allowance_pos ha hb hc (by omega : 0 < p) hpq x y)
  exact not_le_of_gt (h'.trans_le (edge h u dz nz ha hb hc he))

theorem alternative (hpq : q ≤ p) (hpr : r ≤ p) (hq : 4 ≤ q) (hr : 4 ≤ r)
    (h : Worst p q r x y D) (g : Worst p r q x z D) (u : united x y z) :
    ¬ edgeBound p q r x y ∨ ¬ edgeBound p r q x z := by
  rcases le_total ((half r)*(half p+half q)*((q:ℝ)-purity y))
      ((half q)*(half p+half r)*((r:ℝ)-purity z)) with e|e
  · exact Or.inl (edge_failure hpq hq hr h u g.dy g.ny e)
  · exact Or.inr (edge_failure hpr hr hq g u.flip h.dy h.ny e)

lemma turn_worst (h : Worst p q r x y D) : Worst r p q (third x y) x D := by
  have a : Removal.Extremal p q r x y := ⟨h.toMaximizes,h.dim,h.positive⟩
  refine ⟨a.left_pair,by have := h.dim; omega,h.large,h.controls,?_⟩
  rw [a.third_left_sq,h.sharp,factor,factor,yang_cycle (r/2) (p/2) (q/2)]

/-- It suffices to control a single derivative sum with the largest degree
differentiated, and any of the other two degrees left undifferentiated. -/
theorem all_of_edge (he : Fintype.card ι = 2*m) (hn : n ≤ m) (hk : K ≤ 2*n)
    (H : ∀ p q r : ℕ, 4 ≤ q → 4 ≤ r → q ≤ p → r ≤ p → p%2+q%2+r%2=2 →
      ∀ x y : State ι, ∀ D, Worst p q r x y D → edgeBound p q r x y) :
    DensityBound ι (2*n) K (catalogue m n K) := by
  apply all_of_five he hn hk
  intro B A C hb hab hc x y D h
  have e : Removal.Extremal (2*A+1) (2*B+1) (2*C) x y :=
    ⟨h.toMaximizes,h.dim,h.positive⟩
  have u : united x y (third x y) := total e ⟨A+B+1,by omega⟩
  rcases le_total (2*C) (2*A+1) with g|g
  · have h' := (turn_worst h).flip
    rcases alternative (by omega) g (by omega) (by omega) h h' u with f|f
    · exact f (H _ _ _ (by omega) (by omega) (by omega) g (by omega) _ _ _ h)
    · exact f (H _ _ _ (by omega) (by omega) g (by omega) (by omega) _ _ _ h')
  · have g1 := turn_worst h
    have g2 := h.rotate.flip
    rcases alternative g (by omega) (by omega) (by omega) g1 g2 u.turn with f|f
    · exact f (H _ _ _ (by omega) (by omega) g (by omega) (by omega) _ _ _ g1)
    · exact f (H _ _ _ (by omega) (by omega) (by omega) g (by omega) _ _ _ g2)
end
end B26.Color.Slope
