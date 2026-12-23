import Alternating
import PairForm
import Mathlib.Algebra.Order.Chebyshev

/-! Energies of a two-form written as a sum of disjoint pairs. The bounds
count how many pairs can contribute to one determinant, so they hold when
some orbitals have no partner. -/
namespace B26.Color.ThreeSharp
open Finset B26.Fock
open scoped ComplexConjugate
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι]

lemma sq_cre (i : ι) (x : State ι) : Fock.sq (cre i x) = Fock.sq x - Fock.sq (ann i x) := by
  have hc := congrArg (fun s => ip s x) (car_index i i x)
  simp only [if_true,ip_add,adjoint] at hc
  rw [ip_comm (ann i (cre i x)),← adjoint] at hc
  unfold Fock.sq
  linarith

omit [LinearOrder ι] in
lemma sq_neg (x : State ι) : Fock.sq (-x) = Fock.sq x := by
  rw [← neg_one_smul ℝ x,sq_scale]; norm_num

lemma innerC_cre (i : ι) (x y : State ι) : innerC (cre i x) y = innerC x (ann i y) := by
  have h := adj_innerC (fun k => if k = i then (1:ℂ) else 0) x y
  simpa [create,annihilate,apply_ite (fun z : ℂ => conj z),ite_smul] using h

structure Pairing (ι : Type) (s : ℕ) where
  f : Fin s → ι
  g : Fin s → ι
  hf : Function.Injective f
  hg : Function.Injective g
  fg : ∀ i j, f i ≠ g j

namespace Pairing
variable {s : ℕ} (Q : Pairing ι s) (w : Fin s → ℂ)

def form : State ι := ∑ i, w i • cre (Q.f i) (cre (Q.g i) vacuum)

/-- The weight on determinants avoiding both members of a pair. -/
def void (i : Fin s) (t : State ι) := Fock.sq (cre (Q.f i) (cre (Q.g i) t))
def full (i : Fin s) (t : State ι) := Fock.sq (ann (Q.g i) (ann (Q.f i) t))
def load (i : Fin s) (t : State ι) := Fock.sq (ann (Q.f i) t) + Fock.sq (ann (Q.g i) t)

lemma void_eq (i : Fin s) (t : State ι) :
    Q.void i t = Fock.sq t - Q.load i t + Q.full i t := by
  have h : ann (Q.f i) (cre (Q.g i) t) = -cre (Q.g i) (ann (Q.f i) t) := by
    have e := car_index (Q.f i) (Q.g i) t
    rw [if_neg (Q.fg i i)] at e
    exact eq_neg_of_add_eq_zero_left e
  rw [void,sq_cre,h,sq_neg,sq_cre,sq_cre,load,full]
  ring

lemma ann_le (i : ι) (x : State ι) : Fock.sq (ann i x) ≤ Fock.sq x := by
  linarith only [sq_cre i x,sq_nn (cre i x)]

lemma full_le (i : Fin s) (t : State ι) : 2*Q.full i t ≤ Q.load i t := by
  have a := ann_le (Q.g i) (ann (Q.f i) t)
  have b := ann_le (Q.f i) (ann (Q.g i) t)
  have e : Q.full i t = Fock.sq (ann (Q.f i) (ann (Q.g i) t)) := by
    rw [full,eq_neg_of_add_eq_zero_left (ann_anti (Q.g i) (Q.f i) t),sq_neg]
  rw [← e] at b
  change Q.full i t ≤ _ at a
  unfold load
  linarith only [a,b]

lemma full_nn (i : Fin s) (t : State ι) : 0 ≤ Q.full i t := sq_nn _
lemma void_nn (i : Fin s) (t : State ι) : 0 ≤ Q.void i t := sq_nn _
lemma load_nn (i : Fin s) (t : State ι) : 0 ≤ Q.load i t := add_nonneg (sq_nn _) (sq_nn _)

lemma void_le (i : Fin s) (t : State ι) : 2*Q.void i t ≤ 2*Fock.sq t - Q.load i t := by
  linarith only [Q.void_eq i t,Q.full_le i t]

lemma void_le_one (i : Fin s) (t : State ι) : Q.void i t ≤ Fock.sq t := by
  linarith only [Q.void_le i t,Q.load_nn i t,Q.void_nn i t]

lemma load_le (i : Fin s) (t : State ι) : Q.load i t ≤ 2*Fock.sq t := by
  linarith only [Q.void_le i t,Q.void_nn i t]

omit [Fintype ι] in
lemma ann_form (l : ι) : ann l (Q.form w) =
    ∑ i, w i • ((if l = Q.f i then cre (Q.g i) vacuum else 0) -
      (if l = Q.g i then cre (Q.f i) (vacuum : State ι) else 0)) := by
  unfold form
  rw [ann_finsum]
  refine sum_congr rfl fun i _ => ?_
  rw [ann_scale]
  congr 1
  have a (j k : ι) (z : State ι) : ann j (cre k z) = (if j = k then z else 0) - cre k (ann j z) := by
    rw [eq_sub_iff_add_eq]; exact car_index j k z
  have z (k : ι) : cre k (0:State ι) = 0 := by funext s; simp [cre]
  rw [a,a,vac_ann,z,sub_zero]
  congr 1
  split
  · rfl
  · exact z _

lemma single_inner (a b : ι) :
    innerC (cre a (vacuum : State ι)) (cre b vacuum) = if a = b then 1 else 0 := by
  have h := car_index a b (vacuum : State ι)
  have z : cre b (0:State ι) = 0 := by funext s; simp [cre]
  rw [vac_ann,z,add_zero] at h
  rw [innerC_cre,h]
  split
  · rw [innerC_self,vac_sq]; simp
  · simp [innerC]

lemma gram_form (l k : ι) : innerC (ann l (Q.form w)) (ann k (Q.form w)) =
    ∑ i, ((‖w i‖^2:ℝ):ℂ) * ((if l = Q.f i ∧ k = Q.f i then 1 else 0) +
      (if l = Q.g i ∧ k = Q.g i then 1 else 0)) := by
  have isub (x y z : State ι) : innerC (x-y) z = innerC x z - innerC y z := by
    simp [innerC,sub_mul,sum_sub_distrib]
  have isub' (x y z : State ι) : innerC x (y-z) = innerC x y - innerC x z := by
    simp [innerC,mul_sub,sum_sub_distrib]
  have i0 (x : State ι) : innerC 0 x = 0 := by simp [innerC]
  have i0' (x : State ι) : innerC x 0 = 0 := by simp [innerC]
  let E (i : Fin s) (l : ι) : State ι := (if l = Q.f i then cre (Q.g i) vacuum else 0) -
    (if l = Q.g i then cre (Q.f i) vacuum else 0)
  have key (i j : Fin s) : innerC (E i l) (E j k) = if i = j then
      ((if l = Q.f i ∧ k = Q.f i then (1:ℂ) else 0) + (if l = Q.g i ∧ k = Q.g i then 1 else 0))
      else 0 := by
    have e1 : (Q.g i = Q.g j) = (i = j) := by simp [Q.hg.eq_iff]
    have e2 : (Q.f i = Q.f j) = (i = j) := by simp [Q.hf.eq_iff]
    have e3 : (Q.g i = Q.f j) = False := by simp [Ne.symm (Q.fg j i)]
    have e4 : (Q.f i = Q.g j) = False := by simp [Q.fg i j]
    have e5 (a : Fin s) : (Q.f a = Q.g a) = False := by simp [Q.fg a a]
    have e6 (a : Fin s) : (Q.g a = Q.f a) = False := by simp [Ne.symm (Q.fg a a)]
    unfold E
    rw [isub,isub',isub']
    by_cases hij : i = j
    · subst j
      by_cases h1 : l = Q.f i <;> by_cases h2 : l = Q.g i <;> by_cases h3 : k = Q.f i <;>
        by_cases h4 : k = Q.g i <;>
        first
        | exact absurd (h1.symm.trans h2) (Q.fg i i)
        | exact absurd (h3.symm.trans h4) (Q.fg i i)
        | simp [h1,h2,h3,h4,i0,i0',single_inner,e5,e6]
    · rw [if_neg hij]
      by_cases h1 : l = Q.f i <;> by_cases h2 : l = Q.g i <;> by_cases h3 : k = Q.f j <;>
        by_cases h4 : k = Q.g j <;>
        simp [h1,h2,h3,h4,i0,i0',single_inner,e1,e2,e3,e4,e5,e6,hij]
  rw [ann_form,ann_form,innerC_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [innerC_sum',sum_eq_single_of_mem i (mem_univ _)]
  · rw [innerC_smul,innerC_smul']
    change _ * (_ * innerC (E i l) (E i k)) = _
    rw [key,if_pos rfl,Complex.ofReal_pow,← Complex.conj_mul']
    ring
  · intro j _ hj
    rw [innerC_smul,innerC_smul']
    change _ * (_ * innerC (E i l) (E j k)) = _
    rw [key,if_neg (Ne.symm hj),mul_zero,mul_zero]

theorem tr_form (t : State ι) :
    tr t (Q.form w) = ((∑ i, ‖w i‖^2*Q.load i t : ℝ):ℂ) := by
  unfold tr
  simp only [gram_form,mul_sum]
  rw [sum_congr rfl fun k _ => sum_comm]
  rw [sum_comm,Complex.ofReal_sum]
  refine sum_congr rfl fun i _ => ?_
  have h (a : ι) : ∑ k, ∑ l, innerC (ann k t) (ann l t) *
      (((‖w i‖^2:ℝ):ℂ)*(if l = a ∧ k = a then 1 else 0)) =
      ((‖w i‖^2*Fock.sq (ann a t) : ℝ):ℂ) := by
    rw [sum_eq_single_of_mem a (mem_univ _),sum_eq_single_of_mem a (mem_univ _)]
    · rw [if_pos ⟨rfl,rfl⟩,innerC_self]; push_cast; ring
    · intro l _ hl; simp [hl]
    · intro k _ hk; simp [hk]
  simp only [mul_add,sum_add_distrib,h,load]
  push_cast
  ring

omit [Fintype ι] in
lemma form_deg : Degree 2 (Q.form w) := by
  intro t ht
  rw [form,Finset.sum_apply]
  refine sum_eq_zero fun i _ => ?_
  rw [Pi.smul_apply,cre_deg (cre_deg vac_deg _) _ t ht,smul_zero]

lemma form_sq : Fock.sq (Q.form w) = ∑ i, ‖w i‖^2 := by
  have h := ann_trace (Q.form_deg w)
  have e (l : ι) : Fock.sq (ann l (Q.form w)) =
      ∑ i, ‖w i‖^2 * ((if l = Q.f i then 1 else 0) + (if l = Q.g i then 1 else 0)) := by
    have g := Q.gram_form w l l
    simp only [and_self] at g
    rw [innerC_self] at g
    have g' := congrArg Complex.re g
    rw [Complex.ofReal_re,Complex.re_sum] at g'
    rw [g']
    refine sum_congr rfl fun i _ => ?_
    split <;> split <;> simp [-Complex.ofReal_pow]
  simp only [e] at h
  rw [sum_comm] at h
  simp only [← mul_sum,sum_add_distrib,sum_ite_eq',mem_univ,if_true] at h
  rw [← sum_mul] at h
  push_cast at h
  linarith only [h]

lemma form_load (i : Fin s) : Q.load i (Q.form w) = 2*‖w i‖^2 := by
  have e (l : ι) : Fock.sq (ann l (Q.form w)) =
      ∑ i, ‖w i‖^2 * ((if l = Q.f i then 1 else 0) + (if l = Q.g i then 1 else 0)) := by
    have g := Q.gram_form w l l
    simp only [and_self] at g
    rw [innerC_self] at g
    have g' := congrArg Complex.re g
    rw [Complex.ofReal_re,Complex.re_sum] at g'
    rw [g']
    refine sum_congr rfl fun i _ => ?_
    split <;> split <;> simp [-Complex.ofReal_pow]
  rw [load,e,e]
  simp only [Q.hf.eq_iff,Q.hg.eq_iff,Q.fg,fun i j => Ne.symm (Q.fg i j),if_false,add_zero,
    zero_add,mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,if_true]
  ring

omit [Fintype ι] in
lemma wedge_form (t : State ι) :
    wedge (Q.form w) t = ∑ i, w i • cre (Q.f i) (cre (Q.g i) t) := by
  unfold form
  rw [wedge_lsum]
  refine sum_congr rfl fun i _ => ?_
  rw [wedge_cl,cre_wedge_l,cre_wedge_l,wedge_empty vac_deg]
  simp [vacuum]

omit [LinearOrder ι] in
lemma ext_inner {a b : State ι} (h : ∀ u, innerC u a = innerC u b) : a = b := by
  apply ext_ip
  intro u
  simpa only [innerC,Complex.re_sum,ip] using congrArg Complex.re (h u)

lemma cut_form (t : State ι) :
    rightCut (Q.form w) t = ∑ i, conj (w i) • ann (Q.g i) (ann (Q.f i) t) := by
  apply ext_inner
  intro u
  rw [inner_rightCut,wedge_form]
  simp only [innerC_sum,innerC_sum',innerC_smul,innerC_smul',innerC_cre]

omit [LinearOrder ι] in
/-- Count the nonzero terms in each coordinate. -/
lemma energy_count {m : ℕ} (z : Fin s → State ι)
    (h : ∀ S, (univ.filter fun i => z i S ≠ 0).card ≤ m) (v : Fin s → ℂ) :
    Fock.sq (∑ i, v i • z i) ≤ m * ∑ i, ‖v i‖^2*Fock.sq (z i) := by
  have e : ∑ i, ‖v i‖^2*Fock.sq (z i) = ∑ S, ∑ i, ‖v i * z i S‖^2 := by
    rw [sum_comm]
    simp only [sq_eq,mul_sum,norm_mul,mul_pow]
  rw [e,sq_eq,mul_sum]
  refine sum_le_sum fun S _ => ?_
  have hs : (∑ i, v i • z i) S = ∑ i ∈ univ.filter (fun i => z i S ≠ 0), v i * z i S := by
    rw [Finset.sum_apply,sum_filter]
    refine sum_congr rfl fun i _ => ?_
    by_cases h0 : z i S = 0 <;> simp [h0]
  rw [hs]
  have a := norm_sum_le (univ.filter fun i => z i S ≠ 0) fun i => v i * z i S
  have b := sq_sum_le_card_mul_sum_sq (s:=univ.filter fun i => z i S ≠ 0)
    (f:=fun i => ‖v i * z i S‖)
  refine (pow_le_pow_left₀ (norm_nonneg _) a 2).trans (b.trans ?_)
  refine mul_le_mul (by exact_mod_cast h S) (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    fun _ _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

omit [Fintype ι] in
lemma pairs_in (I : Finset (Fin s)) (S : Finset ι)
    (h : ∀ i ∈ I, Q.f i ∈ S ∧ Q.g i ∈ S) : 2*I.card ≤ S.card := by
  have d : Disjoint (I.image Q.f) (I.image Q.g) := by
    rw [disjoint_left]
    intro a ha hb
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,hj⟩ := mem_image.mp hb
    exact Q.fg i j hj.symm
  have c := card_union_of_disjoint d
  rw [card_image_of_injective _ Q.hf,card_image_of_injective _ Q.hg] at c
  have l : (I.image Q.f ∪ I.image Q.g).card ≤ S.card := card_le_card (by
    intro a ha
    rcases mem_union.mp ha with h1|h1
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h1; exact (h i hi).1
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h1; exact (h i hi).2)
  omega

theorem wedge_energy {q m : ℕ} {t : State ι} (ht : Degree q t) (hm : q+2 ≤ 2*m+1) :
    Fock.sq (wedge (Q.form w) t) ≤ m * ∑ i, ‖w i‖^2*Q.void i t := by
  rw [wedge_form]
  refine energy_count _ (fun S => ?_) w
  by_cases hS : S.card = q+1+1
  · have h := Q.pairs_in (univ.filter fun i => cre (Q.f i) (cre (Q.g i) t) S ≠ 0) S (by
      intro i hi
      have hn := (mem_filter.mp hi).2
      by_cases h1 : Q.f i ∈ S
      · refine ⟨h1,?_⟩
        by_contra h2
        exact hn (by simp [cre,h2])
      · exact absurd (by simp [cre,h1]) hn)
    omega
  · rw [filter_eq_empty_iff.mpr]
    · simp
    · intro i _
      rw [not_not]
      exact cre_deg (cre_deg ht _) _ S hS

theorem cut_energy {q m : ℕ} {t : State ι} (ht : Degree q t) {e : ι} (he : ann e t = 0)
    (hf : ∀ i, Q.f i ≠ e) (hg : ∀ i, Q.g i ≠ e) (hm : Fintype.card ι + 1 ≤ q+2*m+1) :
    Fock.sq (rightCut (Q.form w) t) ≤ m * ∑ i, ‖w i‖^2*Q.full i t := by
  rw [cut_form]
  have h := energy_count (m:=m) (fun i => ann (Q.g i) (ann (Q.f i) t)) (fun S => ?_)
    (fun i => conj (w i))
  · simpa only [Complex.norm_conj,full] using h
  let I := univ.filter fun i => ann (Q.g i) (ann (Q.f i) t) S ≠ 0
  change I.card ≤ m
  rcases I.eq_empty_or_nonempty with h0|⟨j,hj⟩
  · rw [h0]; simp
  have val (i : Fin s) (hi : i ∈ I) : Q.f i ∉ S ∧ Q.g i ∉ S ∧
      t (insert (Q.f i) (insert (Q.g i) S)) ≠ 0 := by
    have hn := (mem_filter.mp hi).2
    have h1 : Q.g i ∉ S := fun h => hn (by simp [ann,h])
    have h2 : Q.f i ∉ S := fun h => hn (by simp [ann,h1,h])
    exact ⟨h2,h1,fun h => hn (by simp [ann,h1,h2,Q.fg i i,h])⟩
  have e0 (T : Finset ι) (h : t T ≠ 0) : e ∉ T := by
    intro hT
    have a := congrFun he (T.erase e)
    simp only [ann,notMem_erase,if_false,insert_erase hT,Pi.zero_apply] at a
    have p : phase e (T.erase e) ≠ 0 := by simp [phase]
    exact h ((mul_eq_zero.mp a).resolve_left p)
  obtain ⟨a,b,c⟩ := val j hj
  have eS : e ∉ S := fun h => e0 _ c (by simp [h])
  have card : S.card + 2 = q := by
    by_contra hne
    refine c (ht _ ?_)
    rw [card_insert_of_notMem (by simp [a,Q.fg j j]),card_insert_of_notMem b]
    omega
  have h := Q.pairs_in I (insert e S)ᶜ (by
    intro i hi
    obtain ⟨a,b,_⟩ := val i hi
    simp [a,b,hf i,hg i])
  rw [card_compl,card_insert_of_notMem eS] at h
  have := card_le_univ (insert e S)
  rw [card_insert_of_notMem eS] at this
  omega

end Pairing
end
end B26.Color.ThreeSharp
