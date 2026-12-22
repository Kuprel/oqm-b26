import B26.RestoreStep

/-! The simultaneous one-particle constraint in all three orientations. -/
namespace B26.Color.Slope
open Finset B26.Fock
open scoped ComplexConjugate
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι]
variable {p q r : ℕ} {x y z : State ι} {D : ℝ}

lemma star_inner (x y : State ι) : innerC (holes x) (holes y) = innerC y x := by
  unfold innerC
  refine Fintype.sum_bijective (fun s : Finset ι => sᶜ)
    (Function.Involutive.bijective compl_compl) _ _ fun s => ?_
  have e : conj (sign sᶜ s) * sign sᶜ s = 1 := by
    simp [sign,phase,← prod_mul_distrib,← mul_pow]
  simp only [holes,map_mul,starRingEnd_self_apply]
  linear_combination (x sᶜ * conj (y sᶜ))*e

lemma ann_star (hx : Degree p x) (hp : Even p) (i : ι) :
    ann i (holes x) = holes (cre i x) := by
  have e : Degree 1 (cre i (vacuum : State ι)) := cre_deg vac_deg _
  have a := cut_holes hx (cre i vacuum)
  rw [cut_single e,cre_wedge_r hx,vac_right,hp.neg_one_pow,one_smul] at a
  have b (j : ι) : ann j (cre i (vacuum : State ι)) ∅ = if j=i then 1 else 0 := by
    have g := congrFun (car_index j i (vacuum : State ι)) ∅
    rw [Pi.add_apply,vac_ann] at g
    split_ifs at * <;> simpa [cre,vacuum] using g
  simpa [b,annihilate,ite_smul] using a

lemma flip_cre (i j : ι) (x : State ι) :
    innerC (cre j x) (cre i x) + oneBody x i j =
      if i=j then (Fock.sq x : ℂ) else 0 := by
  have e := congrArg (innerC x) (car_index j i x)
  have e0 : innerC x (cre i (ann j x)) = innerC (ann i x) (ann j x) := by
    rw [← innerC_flip (cre i _) x,adj_cre,innerC_flip]
  rw [innerC_add',← adj_cre,e0] at e
  change _ + innerC (ann i x) (ann j x) = _
  by_cases h : i=j
  · subst j; simpa [innerC_self] using e
  · simpa [h,Ne.symm h,show innerC x 0 = 0 by simp [innerC]] using e

theorem star_body (hx : Degree p x) (hp : Even p) (i j : ι) :
    oneBody (holes x) i j + oneBody x i j =
      if i=j then (Fock.sq x : ℂ) else 0 := by
  rw [oneBody,ann_star hx hp,ann_star hx hp,star_inner,flip_cre]

theorem total (h : Removal.Extremal p q r x y) (he : Even (p+q)) (i j : ι) :
    oneBody x i j + oneBody y i j + oneBody (third x y) i j = if i=j then 1 else 0 := by
  have e := star_body (wedge_deg h.dx h.dy) he i j
  rw [h.toMaximizes.one_body] at e
  let F := Fock.sq (wedge x y)
  have a : oneBody (third x y) i j = (F:ℂ)⁻¹ * oneBody (holes (wedge x y)) i j := by
    rw [oneBody,third,← Complex.coe_smul,ann_scale,ann_scale,innerC_smul,innerC_smul',
      Complex.conj_ofReal,← mul_assoc,← Complex.ofReal_mul,← _root_.sq,inv_pow,Real.sq_sqrt h.positive.le,
      Complex.ofReal_inv]
    rfl
  rw [a]
  apply mul_left_cancel₀ (show (F:ℂ) ≠ 0 by exact_mod_cast h.positive.ne')
  rw [mul_add,mul_inv_cancel_left₀ (show (F:ℂ) ≠ 0 by exact_mod_cast h.positive.ne'),add_comm]
  rw [e]
  split <;> simp [F]

end
end B26.Color.Slope

namespace B26.Color.Slope
open Finset B26.Fock
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι]
variable {p q r : ℕ} {x y z : State ι}
variable {a b c : ℝ}

def purity (x : State ι) := ∑ i, ∑ j, ‖oneBody x i j‖^2
def speed (x y : State ι) := ∑ i, Fock.sq (wedge (ann i x) y)
def diff (a b : ℝ) (X Y : ℂ) := ‖(b:ℂ)*X - (a:ℂ)*Y‖^2
def delta (a b : ℝ) (x y : State ι) :=
  ∑ i, ∑ j, diff a b (oneBody x i j) (oneBody y i j)

lemma distance (ha : 0 < a) (hb : 0 < b) (x y : State ι) (i j : ι) :
    (a+b)^2 * ‖offset x y (a/(a+b)) i j‖^2 =
      diff a b (oneBody x i j) (oneBody y i j) := by
  have e : (a+b) • offset x y (a/(a+b)) i j =
      (b:ℂ)*oneBody x i j - (a:ℂ)*oneBody y i j := by
    rw [offset,← Complex.coe_smul,smul_eq_mul]
    push_cast
    have he : (a:ℂ)+b ≠ 0 := by exact_mod_cast (show a+b ≠ 0 by positivity)
    field_simp
    ring
  rw [diff,← e,norm_smul,Real.norm_of_nonneg (show 0 ≤ a+b by positivity),mul_pow]

lemma spread (a b c : ℝ) (X Y Z : ℂ) :
    c*diff a b X Y + a*diff b c Y Z + b*diff c a Z X =
    (a+b+c)*(b*c*‖X‖^2+c*a*‖Y‖^2+a*b*‖Z‖^2)-a*b*c*‖X+Y+Z‖^2 := by
  simp only [diff,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

lemma estimate (h : Maximizes p q x y) (ha : 0 < a) (hb : 0 < b) :
    Fock.sq (wedge x y) * (2*a*b*p + a^2*(p-q) + delta a b x y) ≤
      (a+b)^2 * speed x y := by
  have e := mul_le_mul_of_nonneg_left (h.derivative (a/(a+b))) (sq_nonneg (a+b))
  have u : delta a b x y = (a+b)^2 * ∑ i, ∑ j, ‖offset x y (a/(a+b)) i j‖^2 := by
    simp only [delta,mul_sum,distance ha hb]
  rw [u,speed]
  have g : 2*a*b*p + a^2*(p-q) = (a+b)^2*(2*(a/(a+b))*p-(a/(a+b))^2*(p+q)) := by
    field_simp
    ring
  rw [g]
  linarith only [e]
end
end B26.Color.Slope

namespace B26.Color.Slope
open Finset B26.Fock
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι]
variable {p q r m n K : ℕ} {x y z : State ι} {a b c D : ℝ}

lemma triangle (h : Removal.Extremal p q r x y) (he : Even (p+q)) (a b c : ℝ) :
    let z := third x y
    c*delta a b x y + a*delta b c y z + b*delta c a z x =
      (a+b+c)*(b*c*purity x+c*a*purity y+a*b*purity z)-a*b*c*(p+q+r) := by
  dsimp only
  have g (i : ι) : ∑ j, ‖oneBody x i j + oneBody y i j + oneBody (third x y) i j‖^2 = 1 := by
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · simp [total h he]
    · intro j _ hj; simp [total h he,Ne.symm hj]
  have v := sum_congr (s₁:=univ) rfl (fun i _ => g i)
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one,h.dim,Nat.cast_add] at v
  rw [← v]
  simp only [delta,purity,mul_sum,← sum_add_distrib,← sum_sub_distrib,spread]

/-- Weighted sum over the three ways to move an orbital from
one input to the product of the other two. -/
def numerator (a b c : ℝ) (x y z : State ι) :=
  c*(a+b)^2*speed x y + a*(b+c)^2*speed y z + b*(c+a)^2*speed z x

def budget (p q r : ℕ) (a b c : ℝ) (x y z : State ι) :=
  c*a^2*(p-q) + a*b^2*(q-r) + b*c^2*(r-p) + a*b*c*(p+q+r) +
  (a+b+c)*(b*c*purity x+c*a*purity y+a*b*purity z)

theorem cycle (h : Removal.Extremal p q r x y) (he : Even (p+q))
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Fock.sq (wedge x y) * budget p q r a b c x y (third x y) ≤
      numerator a b c x y (third x y) := by
  have x1 := mul_le_mul_of_nonneg_left (estimate h.toMaximizes ha hb) hc.le
  have y1 := mul_le_mul_of_nonneg_left (estimate h.rotate hb hc) ha.le
  have z1 := mul_le_mul_of_nonneg_left (estimate h.left_pair hc ha) hb.le
  rw [h.toMaximizes.third_sq h.dim] at y1
  rw [h.third_left_sq] at z1
  have t := triangle h he a b c
  dsimp only at t
  unfold budget numerator
  linear_combination x1+y1+z1 - Fock.sq (wedge x y)*t

lemma budget_pos (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hp : (p:ℝ)=2*a+1) (hq : (q:ℝ)=2*b+1) (hr : (r:ℝ)=2*c)
    (hc' : 1 ≤ c) (x y z : State ι) : 0 < budget p q r a b c x y z := by
  have P (u : State ι) : 0 ≤ purity u :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have H : 0 < 2*c*a^3 + a*b^2*(2*b+1) + b*c^2*(2*c-1) + a*b*c*2 := by
    have : 0 < 2*c-1 := by linarith
    positivity
  rw [budget,hp,hq,hr]
  have H' := mul_nonneg (show 0 ≤ a+b+c by positivity)
    (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg hb.le hc.le) (P x))
       (mul_nonneg (mul_nonneg hc.le ha.le) (P y))) (mul_nonneg (mul_nonneg ha.le hb.le) (P z)))
  linarith only [H,H']

/-- A violating maximum forces the weighted sum of the three
derivative norms strictly above its proposed bound. -/
theorem violation {A B C : ℕ}
    (ha : 0 < A) (hb : 0 < B) (hc : 0 < C)
    (h : Worst (2*A+1) (2*B+1) (2*C) x y D) :
    let z := third x y
    yang A B C * budget (2*A+1) (2*B+1) (2*C) A B C x y z <
      numerator A B C x y z := by
  have a : Removal.Extremal (2*A+1) (2*B+1) (2*C) x y :=
    ⟨h.toMaximizes,h.dim,h.positive⟩
  have he : Even (2*A+1+(2*B+1)) := ⟨A+B+1,by omega⟩
  have hf : yang A B C < Fock.sq (wedge x y) := by
    rw [h.sharp,factor,show (2*A+1)/2=A by omega,show (2*B+1)/2=B by omega,
      show 2*C/2=C by omega]
    exact lt_mul_of_one_lt_left (yang_pos ..) h.large
  apply lt_of_lt_of_le _ (cycle a he (by positivity) (by positivity) (by positivity))
  exact mul_lt_mul_of_pos_right hf (budget_pos (by positivity) (by positivity)
    (by positivity) (by push_cast; rfl) (by push_cast; rfl) (by push_cast; rfl)
    (by exact_mod_cast hc) _ _ _)

/-- The same three pieces of one-body information suffice at every cut. -/
theorem all_of_cycle (he : Fintype.card ι = 2*m) (hn : n ≤ m) (hk : K ≤ 2*n)
    (H : ∀ A B C : ℕ, 2 ≤ B → B ≤ A → 2 ≤ C →
      ∀ x y : State ι, ∀ D, Worst (2*A+1) (2*B+1) (2*C) x y D →
        let z := third x y
        numerator A B C x y z ≤
          yang A B C * budget (2*A+1) (2*B+1) (2*C) A B C x y z) :
    DensityBound ι (2*n) K (catalogue m n K) := by
  apply all_of_five he hn hk
  intro B A C hb hab hc x y D h
  exact not_lt_of_ge (H A B C hb hab hc x y D h)
    (violation (by omega) (by omega) (by omega) h)

end
end B26.Color.Slope
