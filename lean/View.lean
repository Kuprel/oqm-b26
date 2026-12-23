import ThreeForm
import Dual
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The coordinates of a state in an arbitrary orthonormal orbital basis.
Passing to these coordinates respects contractions, exterior products and
inner products, so any finite list of states can be moved simultaneously. -/
namespace B26.Fock
open Finset
open scoped ComplexConjugate
noncomputable section
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

lemma car_pair (e f : ι → ℂ) (x : State ι) :
    annihilate e (create f x) + create f (annihilate e x) =
      (∑ i, conj (e i) * f i) • x := by
  have hc (j : ι) (g : ι → State ι) : cre j (∑ k, g k) = ∑ k, cre j (g k) := by
    funext s
    by_cases hs : j ∈ s <;> simp [cre,hs,Finset.sum_apply,mul_sum]
  unfold annihilate create
  simp only [ann_finsum,ann_scale,hc,cre_scale,smul_sum]
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib,sum_smul]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib,sum_eq_single i]
  · rw [smul_comm (f i),← smul_add,← smul_add,car_index,if_pos rfl,smul_smul]
  · intro j _ hj
    rw [smul_comm (f j),← smul_add,← smul_add,car_index,if_neg (Ne.symm hj),
      smul_zero,smul_zero]
  · simp

lemma create_deg {p : ℕ} {x : State ι} (hx : Degree p x) (e : ι → ℂ) :
    Degree (p+1) (create e x) := by
  intro s hs
  rw [create,Finset.sum_apply]
  exact sum_eq_zero fun i _ => by rw [Pi.smul_apply,cre_deg hx i s hs,smul_zero]

lemma rows_ortho {v : ι → ι → ℂ}
    (h : ∀ j k, ∑ i, v i j * conj (v i k) = if j = k then 1 else 0) (i j : ι) :
    ∑ k, conj (v i k) * v j k = if i = j then 1 else 0 := by
  let A : Matrix ι ι ℂ := Matrix.of v
  have h : A.conjTranspose * A = 1 := by
    apply Matrix.ext
    intro j k
    have e := congrArg conj (h j k)
    simp only [map_sum,map_mul,starRingEnd_self_apply] at e
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,Matrix.one_apply]
    refine (Eq.trans ?_ e).trans (by split <;> simp)
    exact sum_congr rfl fun i _ => rfl
  have h' := mul_eq_one_comm.mp h
  have e := congrArg (fun B : Matrix ι ι ℂ => B j i) h'
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,Matrix.one_apply] at e
  rw [show (if i = j then (1:ℂ) else 0) = if j = i then 1 else 0 by simp only [eq_comm],← e]
  exact sum_congr rfl fun k _ => mul_comm _ _

namespace Frame
variable (U : Frame ι)

/-- Completeness of the columns already makes the rows orthonormal. -/
def ofComplete (v : ι → ι → ℂ)
    (h : ∀ j k, ∑ i, v i j * conj (v i k) = if j = k then 1 else 0) : Frame ι where
  vec := v
  unit i := by
    have e := rows_ortho h i i
    simp only [Complex.conj_mul',if_true] at e
    exact_mod_cast e
  complete := h

lemma ortho (i j : ι) : ∑ k, conj (U.vec i k) * U.vec j k = if i = j then 1 else 0 :=
  rows_ortho U.complete i j

lemma cut_create (i j : ι) (x : State ι) :
    U.cut i (create (U.vec j) x) =
      (if i = j then x else 0) - create (U.vec j) (U.cut i x) := by
  rw [eq_sub_iff_add_eq,cut,cut,car_pair,U.ortho]
  split <;> simp

def view : ℕ → State ι → State ι
  | 0, x => x
  | p+1, x => (((p+1:ℕ):ℝ)⁻¹) • ∑ i, cre i (view p (U.cut i x))

lemma cut_zero (i : ι) {x : State ι} (hx : Degree 0 x) : U.cut i x = 0 := by
  unfold cut annihilate
  refine sum_eq_zero fun j _ => ?_
  have h : ann j x = 0 := by
    funext s
    simp [ann,hx _ (show (insert j s).card ≠ 0 by simp)]
  rw [h,smul_zero]

lemma view_add (p : ℕ) (x y : State ι) : U.view p (x+y) = U.view p x + U.view p y := by
  induction p generalizing x y with
  | zero => rfl
  | succ p ih => simp only [view,U.plus,ih,cre_add,sum_add_distrib,smul_add]

lemma view_scale (p : ℕ) (a : ℂ) (x : State ι) : U.view p (a • x) = a • U.view p x := by
  induction p generalizing x with
  | zero => rfl
  | succ p ih =>
    simp only [view,U.scale,ih,cre_scale,← smul_sum]
    exact smul_comm _ _ _

lemma view_zero (p : ℕ) : U.view p (0 : State ι) = 0 := by
  have h := U.view_scale p 0 0
  rwa [zero_smul,zero_smul] at h

lemma view_sum {α : Type*} (p : ℕ) (s : Finset α) (f : α → State ι) :
    U.view p (∑ i ∈ s, f i) = ∑ i ∈ s, U.view p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [U.view_zero]
  | insert a s ha ih => rw [sum_insert ha,sum_insert ha,U.view_add,ih]

lemma view_deg {p : ℕ} {x : State ι} (hx : Degree p x) : Degree p (U.view p x) := by
  induction p generalizing x with
  | zero => exact hx
  | succ p ih =>
    intro s hs
    rw [view,Pi.smul_apply,Finset.sum_apply,sum_eq_zero,smul_zero]
    intro i _
    exact cre_deg (ih (U.deg hx i)) i s hs

lemma scaled_number {p : ℕ} {x : State ι} (hx : Degree (p+1) x) :
    x = (((p+1:ℕ):ℂ)⁻¹) • ∑ i, create (U.vec i) (U.cut i x) := by
  rw [U.number_c hx,smul_smul,inv_mul_cancel₀ (by exact_mod_cast Nat.succ_ne_zero p),one_smul]

lemma view_create {p : ℕ} {x : State ι} (hx : Degree p x) (j : ι) :
    U.view (p+1) (create (U.vec j) x) = cre j (U.view p x) := by
  have neg (q : ℕ) (u : State ι) : U.view q (-u) = -U.view q u := by
    rw [← neg_one_smul ℂ u,U.view_scale,neg_one_smul]
  have cneg (i : ι) (u : State ι) : cre i (-u) = -cre i u := by
    rw [← neg_one_smul ℂ u,cre_scale,neg_one_smul]
  have pick (q : ℕ) (u : State ι) : ∑ i, cre i (U.view q (if i = j then u else 0)) =
      cre j (U.view q u) := by
    rw [sum_eq_single_of_mem j (mem_univ _)]
    · rw [if_pos rfl]
    · intro i _ hi
      rw [if_neg hi,U.view_zero]
      funext s; simp [cre]
  induction p generalizing x with
  | zero =>
    rw [view]
    simp only [U.cut_create,U.cut_zero _ hx,view]
    have z : create (U.vec j) (0 : State ι) = 0 := by
      simp [create,show ∀ i : ι, cre i (0:State ι) = 0 by intro i; funext s; simp [cre]]
    have pick0 := pick 0 x
    simp only [view] at pick0
    simp only [z,sub_zero,pick0]
    simp
  | succ p ih =>
    rw [view]
    simp only [U.cut_create,sub_eq_add_neg,U.view_add,cre_add,sum_add_distrib,pick,neg,cneg,
      fun i => ih (U.deg hx i)]
    have sw (i : ι) (u : State ι) : cre i (cre j u) = -cre j (cre i u) :=
      eq_neg_of_add_eq_zero_left (cre_index i j u)
    simp only [sw,neg_neg]
    have hc : ∑ i, cre j (cre i (U.view p (U.cut i x))) =
        ((p+1:ℕ):ℝ) • cre j (U.view (p+1) x) := by
      have hs : cre j (∑ i, cre i (U.view p (U.cut i x))) =
          ∑ i, cre j (cre i (U.view p (U.cut i x))) := by
        funext s
        by_cases hs : j ∈ s <;> simp [cre,hs,Finset.sum_apply,mul_sum]
      rw [view,← Complex.coe_smul (((p+1:ℕ):ℝ)⁻¹),cre_scale,Complex.coe_smul,smul_smul,
        mul_inv_cancel₀ (by positivity),one_smul,hs]
    rw [hc]
    have e : cre j (U.view (p+1) x) + ((p+1:ℕ):ℝ) • cre j (U.view (p+1) x) =
        ((p+1+1:ℕ):ℝ) • cre j (U.view (p+1) x) := by
      rw [Nat.cast_add (p+1) 1,Nat.cast_one,add_smul,one_smul,add_comm]
    rw [e,smul_smul,inv_mul_cancel₀ (by positivity),one_smul]

lemma ann_view {p : ℕ} {x : State ι} (hx : Degree (p+1) x) (j : ι) :
    ann j (U.view (p+1) x) = U.view p (U.cut j x) := by
  have aux (i : ι) (u : State ι) : ann j (cre i u) =
      (if j = i then u else 0) + (-1:ℂ) • cre i (ann j u) := by
    rw [neg_one_smul,← sub_eq_add_neg,eq_sub_iff_add_eq]
    exact car_index j i u
  induction p generalizing x with
  | zero =>
    rw [show U.view (0+1) x = (((((0+1:ℕ):ℝ)⁻¹):ℝ):ℂ) • ∑ i, cre i (U.view 0 (U.cut i x)) by
      rw [Complex.coe_smul]; rfl,ann_scale,ann_finsum]
    have z (i : ι) : ann j (U.view 0 (U.cut i x)) = 0 := by
      have hd := U.view_deg (U.deg hx i)
      funext s
      simp [ann,hd _ (show (insert j s).card ≠ 0 by simp)]
    have cz (i : ι) : cre i (0:State ι) = 0 := by funext s; simp [cre]
    simp only [aux,z,cz,smul_zero,add_zero,sum_ite_eq,mem_univ,if_true]
    simp [view]
  | succ p ih =>
    rw [show U.view (p+1+1) x = (((((p+1+1:ℕ):ℝ)⁻¹):ℝ):ℂ) •
      ∑ i, cre i (U.view (p+1) (U.cut i x)) by rw [Complex.coe_smul]; rfl,ann_scale,ann_finsum]
    simp only [aux,sum_add_distrib,sum_ite_eq,mem_univ,if_true,fun i => ih (U.deg hx i)]
    have sw (i : ι) : cre i (U.view p (U.cut j (U.cut i x))) =
        (-1:ℂ) • cre i (U.view p (U.cut i (U.cut j x))) := by
      rw [U.anti U j i,U.view_scale,cre_scale]
    simp only [sw,smul_smul,neg_mul_neg,one_mul,one_smul]
    have hs : ∑ i, cre i (U.view p (U.cut i (U.cut j x))) =
        (((p+1:ℕ):ℝ):ℂ) • U.view (p+1) (U.cut j x) := by
      rw [view,Complex.coe_smul,smul_smul,mul_inv_cancel₀ (by positivity),one_smul]
    rw [hs]
    have e : U.view (p+1) (U.cut j x) + (((p+1:ℕ):ℝ):ℂ) • U.view (p+1) (U.cut j x) =
        (((p+1+1:ℕ):ℝ):ℂ) • U.view (p+1) (U.cut j x) := by
      rw [Nat.cast_add (p+1) 1,Nat.cast_one,Complex.ofReal_add,add_smul,Complex.ofReal_one,
        one_smul,add_comm]
    rw [e,smul_smul,← Complex.ofReal_mul,inv_mul_cancel₀ (by positivity),Complex.ofReal_one,
      one_smul]

lemma view_wedge {p q : ℕ} {x y : State ι} (hx : Degree p x) (hy : Degree q y) :
    U.view (p+q) (wedge x y) = wedge (U.view p x) (U.view q y) := by
  induction p generalizing x with
  | zero => rw [wedge_empty hx,zero_add,U.view_scale,wedge_empty (U.view_deg hx)]; rfl
  | succ p ih =>
    have hl (i : ι) (u : State ι) :
        wedge (create (U.vec i) u) y = create (U.vec i) (wedge u y) := by
      simp only [create,wedge_lsum,wedge_cl,cre_wedge_l]
    have hn (i : ι) : U.view (p+1+q) (wedge (create (U.vec i) (U.cut i x)) y) =
        wedge (cre i (U.view p (U.cut i x))) (U.view q y) := by
      rw [hl,show p+1+q = p+q+1 by omega,U.view_create (wedge_deg (U.deg hx i) hy),
        ih (U.deg hx i),cre_wedge_l]
    conv_lhs => rw [U.scaled_number hx]
    rw [wedge_cl,U.view_scale,wedge_lsum,U.view_sum]
    simp only [hn]
    rw [← wedge_lsum,view,wedge_singleL,← Complex.coe_smul]
    push_cast
    rfl

lemma view_innerC {p : ℕ} {x : State ι} (hx : Degree p x) {y : State ι} (hy : Degree p y) :
    innerC (U.view p x) (U.view p y) = innerC x y := by
  induction p generalizing x y with
  | zero => rfl
  | succ p ih =>
    have a (i : ι) (u v : State ι) : innerC (cre i u) v = innerC u (ann i v) := by
      have h := adj_innerC (fun k => if k = i then (1:ℂ) else 0) u v
      simpa [create,annihilate,apply_ite (fun z : ℂ => conj z),ite_smul] using h
    conv_lhs => lhs; rw [view]
    rw [← Complex.coe_smul,innerC_smul,innerC_sum]
    simp only [a,U.ann_view hy,fun i => ih (U.deg hx i) (U.deg hy i),U.trace_c hx]
    rw [Complex.conj_ofReal,← mul_assoc,← Complex.ofReal_natCast,← Complex.ofReal_mul,
      inv_mul_cancel₀ (by positivity),Complex.ofReal_one,one_mul]

lemma view_sq {p : ℕ} {x : State ι} (hx : Degree p x) : sq (U.view p x) = sq x := by
  have h := U.view_innerC hx hx
  rw [innerC_self,innerC_self] at h
  exact_mod_cast h

end Frame

/-- The trace of the product of two one-body matrices. -/
def tr (x y : State ι) : ℂ :=
  ∑ i, ∑ j, innerC (ann i x) (ann j x) * innerC (ann j y) (ann i y)

namespace Frame
variable (U : Frame ι)

lemma slide (a b v w : State ι) :
    ∑ i, innerC (U.cut i a) v * innerC w (U.cut i b) =
      ∑ k, innerC (ann k a) v * innerC w (ann k b) := by
  simp only [cut,annihilate,innerC_sum,innerC_sum',innerC_smul,innerC_smul',
    starRingEnd_self_apply,sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  have e (l i : ι) : U.vec i k * innerC (ann k a) v * (conj (U.vec i l) * innerC w (ann l b)) =
      (U.vec i k * conj (U.vec i l)) * (innerC (ann k a) v * innerC w (ann l b)) := by ring
  simp only [e,← sum_mul,U.complete]
  simp

lemma overlap_tr (x y : State ι) : U.overlap x y = tr x y := by
  unfold overlap gram tr
  rw [sum_comm]
  simp only [U.slide x y]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  simp only [mul_comm (innerC (ann k x) _)]
  exact U.slide y x _ _

theorem view_tr {p q : ℕ} {x y : State ι} (hx : Degree (p+1) x) (hy : Degree (q+1) y) :
    tr (U.view (p+1) x) (U.view (q+1) y) = tr x y := by
  rw [← U.overlap_tr x y]
  unfold tr overlap gram
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [U.ann_view hx,U.ann_view hx,U.ann_view hy,U.ann_view hy,
    U.view_innerC (U.deg hx i) (U.deg hx j),U.view_innerC (U.deg hy j) (U.deg hy i)]

end Frame
end
end B26.Fock
