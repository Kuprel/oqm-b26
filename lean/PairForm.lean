import View
import Locked

/-! Every complex two-form is a sum of disjoint pairs in some orthonormal
orbital basis. Prescribed orbitals on which the form vanishes stay fixed. -/
namespace B26.Fock
open Finset
open scoped ComplexConjugate
noncomputable section
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

namespace Frame

def mixVec (v : ι → ι → ℂ) (j k : ι) (α β : ℂ) (i l : ι) : ℂ :=
  if i = j then α*v j l+β*v k l else if i = k then -conj β*v j l+conj α*v k l else v i l

/-- Rotate two members of an orthonormal basis. -/
def mix (U : Frame ι) {j k : ι} (hjk : j ≠ k) {α β : ℂ} (h : ‖α‖^2+‖β‖^2 = 1) : Frame ι :=
  ofComplete (mixVec U.vec j k α β) (by
    intro a b
    have hc : α*conj α+β*conj β = 1 := by
      rw [Complex.mul_conj',Complex.mul_conj']
      exact_mod_cast h
    rw [← U.complete a b,← sub_eq_zero,← sum_sub_distrib,
      Fintype.sum_eq_add j k hjk (by
        intro i hi
        simp [mixVec,hi.1,hi.2])]
    simp only [mixVec,if_true,if_neg (Ne.symm hjk),map_add,map_mul,map_neg,
      starRingEnd_self_apply]
    linear_combination (U.vec j a*conj (U.vec j b)+U.vec k a*conj (U.vec k b))*hc)

lemma mix_first (U : Frame ι) {j k : ι} (hjk : j ≠ k) {α β : ℂ} (h : ‖α‖^2+‖β‖^2 = 1)
    (x : State ι) :
    (U.mix hjk h).cut j x = conj α • U.cut j x + conj β • U.cut k x := by
  simp only [cut,annihilate,mix,ofComplete,mixVec,if_true,smul_sum,← sum_add_distrib,smul_smul,
    ← add_smul,map_add,map_mul]

lemma mix_other (U : Frame ι) {j k i : ι} (hjk : j ≠ k) {α β : ℂ} (h : ‖α‖^2+‖β‖^2 = 1)
    (h1 : i ≠ j) (h2 : i ≠ k) : (U.mix hjk h).vec i = U.vec i := by
  funext l
  simp [mix,ofComplete,mixVec,h1,h2]

lemma cut_congr {U V : Frame ι} {i : ι} (h : U.vec i = V.vec i) (x : State ι) :
    U.cut i x = V.cut i x := by rw [cut,cut,h]

def fixedRows (U : Frame ι) (A : Finset ι) : Set (ι → ι → ℂ) :=
  {v | (∀ j k, ∑ i, v i j * conj (v i k) = if j = k then 1 else 0) ∧ ∀ i ∉ A, v i = U.vec i}

lemma fixedRows_compact (U : Frame ι) (A : Finset ι) : IsCompact (U.fixedRows A) := by
  refine (isCompact_closedBall (0 : ι → ι → ℂ) 1).of_isClosed_subset ?_ ?_
  · have c1 : IsClosed {v : ι → ι → ℂ | ∀ j k, ∑ i, v i j * conj (v i k) =
        if j = k then 1 else 0} := by
      simp only [Set.ofPred_forall]
      refine isClosed_iInter fun j => isClosed_iInter fun k => isClosed_eq ?_ continuous_const
      fun_prop
    have c2 : IsClosed {v : ι → ι → ℂ | ∀ i ∉ A, v i = U.vec i} := by
      simp only [Set.ofPred_forall]
      refine isClosed_iInter fun i => isClosed_iInter fun _ => ?_
      exact isClosed_eq (continuous_apply i) continuous_const
    exact c1.inter c2
  · intro v hv
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    have u := (ofComplete v hv.1).unit i
    have hs := single_le_sum (s := univ) (f := fun k => ‖v i k‖^2)
      (fun _ _ => sq_nonneg _) (mem_univ j)
    change ∑ k, ‖v i k‖^2 = 1 at u
    rw [u] at hs
    nlinarith only [hs]

/-- Maximize one matrix element among the bases with prescribed members. -/
lemma best_pair (U : Frame ι) (ω : State ι) (A : Finset ι) (i j : ι) :
    ∃ V : Frame ι, (∀ l ∉ A, V.vec l = U.vec l) ∧
      ∀ W : Frame ι, (∀ l ∉ A, W.vec l = U.vec l) → ‖W.pair ω i j ∅‖ ≤ ‖V.pair ω i j ∅‖ := by
  have hc : Continuous (fun v : ι → ι → ℂ =>
      ‖annihilate (v j) (annihilate (v i) ω) ∅‖) := by
    apply Continuous.norm
    simp only [annihilate,ann_finsum,ann_scale,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    fun_prop
  obtain ⟨v,hv,hm⟩ := (U.fixedRows_compact A).exists_isMaxOn
    ⟨U.vec,U.complete,fun _ _ => rfl⟩ hc.continuousOn
  refine ⟨ofComplete v hv.1,hv.2,fun W hW => ?_⟩
  exact isMaxOn_iff.mp hm W.vec ⟨W.complete,hW⟩

lemma split_zero {a b : ℂ}
    (h : ∀ α β : ℂ, ‖α‖^2+‖β‖^2 = 1 → ‖conj α*a+conj β*b‖ ≤ ‖a‖) : b = 0 := by
  by_contra hb
  let r := Real.sqrt (‖a‖^2+‖b‖^2)
  have hp : 0 < ‖a‖^2+‖b‖^2 := by have := norm_pos_iff.mpr hb; positivity
  have hr : 0 < r := Real.sqrt_pos_of_pos hp
  have hs : r^2 = ‖a‖^2+‖b‖^2 := Real.sq_sqrt hp.le
  have e := h (a/r) (b/r) (by
    rw [norm_div,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,div_pow,div_pow,
      ← add_div,hs,div_self hp.ne'])
  have k : conj (a/r)*a+conj (b/r)*b = (r:ℂ) := by
    rw [map_div₀,map_div₀,Complex.conj_ofReal,div_mul_eq_mul_div,div_mul_eq_mul_div,
      Complex.conj_mul',Complex.conj_mul',← add_div,div_eq_iff (by exact_mod_cast hr.ne')]
    exact_mod_cast (by rw [← hs]; ring : ‖a‖^2+‖b‖^2 = r*r)
  rw [k,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr] at e
  have : r^2 ≤ ‖a‖^2 := by gcongr
  have := sq_pos_of_pos (norm_pos_iff.mpr hb)
  linarith

variable (U : Frame ι)

lemma cut_self (i : ι) (x : State ι) : U.cut i (U.cut i x) = 0 := by
  have h := U.anti U i i x
  rw [neg_one_smul,← add_eq_zero_iff_eq_neg] at h
  funext s
  exact add_self_eq_zero.mp (congrFun h s)

omit [Fintype ι] in
lemma scalar_vac {x : State ι} (hx : Degree 0 x) : x = x ∅ • vacuum := by
  funext s
  by_cases h : s = ∅
  · subst s; simp [vacuum]
  · simp [vacuum,h,hx s (mt card_eq_zero.mp h)]

lemma create_scale (e : ι → ℂ) (a : ℂ) (x : State ι) : create e (a • x) = a • create e x := by
  simp only [create,cre_scale,smul_sum]
  exact sum_congr rfl fun i _ => smul_comm _ _ _

lemma create_zero (e : ι → ℂ) : create e (0 : State ι) = 0 := by
  have h := create_scale e 0 0
  rwa [zero_smul,zero_smul] at h

lemma one_support {x : State ι} (hx : Degree 1 x) {j : ι} (h : ∀ l, l ≠ j → U.cut l x ∅ = 0) :
    x = U.cut j x ∅ • create (U.vec j) vacuum := by
  have e := U.number_c hx
  rw [Nat.cast_one,one_smul,sum_eq_single_of_mem j (mem_univ _)] at e
  · nth_rw 1 [← e]
    rw [← create_scale,← scalar_vac (U.deg hx j)]
  · intro l _ hl
    rw [scalar_vac (U.deg hx l),h l hl,zero_smul,create_zero]

/-- A two-form is a sum of disjoint pairs from a suitable basis. -/
theorem pair_form (n : ℕ) (U : Frame ι) {ω : State ι} (hω : Degree 2 ω) (A : Finset ι)
    (hA : ∀ i ∉ A, U.cut i ω = 0) (h1 : 2*n ≤ A.card) (h2 : A.card ≤ 2*n+1) :
    ∃ V : Frame ι, (∀ i ∉ A, V.vec i = U.vec i) ∧ ∃ f g : Fin n → ι, ∃ w : Fin n → ℂ,
      Function.Injective f ∧ Function.Injective g ∧ (∀ i j, f i ≠ g j) ∧
      (∀ i, f i ∈ A) ∧ (∀ i, g i ∈ A) ∧
      ω = ∑ i, w i • create (V.vec (f i)) (create (V.vec (g i)) vacuum) := by
  induction n generalizing U ω A with
  | zero =>
    refine ⟨U,fun _ _ => rfl,Fin.elim0,Fin.elim0,Fin.elim0,fun i => i.elim0,fun i => i.elim0,
      fun i => i.elim0,fun i => i.elim0,fun i => i.elim0,?_⟩
    have z (i : ι) : U.cut i ω = 0 := by
      have hd := U.deg hω i
      have e := U.number_c hd
      rw [Nat.cast_one,one_smul] at e
      rw [← e]
      refine sum_eq_zero fun j _ => ?_
      have c : U.cut j (U.cut i ω) = 0 := by
        by_cases hi : i ∈ A
        · by_cases hj : j ∈ A
          · rw [card_le_one.mp h2 i hi j hj,U.cut_self]
          · rw [U.anti U,hA j hj,cut,annihilate]
            simp [show ∀ i : ι, ann i (0:State ι) = 0 by intro i; funext s; simp [ann]]
        · rw [hA i hi,cut,annihilate]
          simp [show ∀ i : ι, ann i (0:State ι) = 0 by intro i; funext s; simp [ann]]
      rw [c,create_zero]
    have e := U.number_c hω
    simp only [z,create_zero,sum_const_zero] at e
    have h : ω = 0 := (smul_eq_zero.mp e.symm).resolve_left (by norm_num)
    simp [h]
  | succ n ih =>
    obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp (by omega : 1 < A.card)
    obtain ⟨V,hV,best⟩ := U.best_pair ω A i j
    have cz (W : Frame ι) (l : ι) : W.cut l (0:State ι) = 0 := by
      rw [cut,annihilate]
      simp [show ∀ i : ι, ann i (0:State ι) = 0 by intro i; funext s; simp [ann]]
    have hA' (l : ι) (hl : l ∉ A) : V.cut l ω = 0 := by
      rw [cut_congr (hV l hl)]; exact hA l hl
    have pswap (W : Frame ι) (a b : ι) : W.pair ω a b ∅ = -W.pair ω b a ∅ := by
      unfold pair
      rw [W.anti W b a,neg_one_smul,Pi.neg_apply]
    have r1 (k : ι) (hk : k ≠ j) : V.pair ω i k ∅ = 0 := by
      by_cases hki : k = i
      · subst k; rw [pair,V.cut_self]; rfl
      by_cases hkA : k ∈ A
      · refine split_zero (a := V.pair ω i j ∅) fun α β h => ?_
        have b := best (V.mix (Ne.symm hk) h) fun l hl => by
          rw [V.mix_other _ h (by rintro rfl; exact hl hj) (by rintro rfl; exact hl hkA),hV l hl]
        rw [pair,cut_congr (V.mix_other (Ne.symm hk) h hij (Ne.symm hki)),V.mix_first] at b
        exact b
      · rw [pswap,pair,hA' k hkA,cz]; simp
    have r2 (k : ι) (hk : k ≠ i) : V.pair ω j k ∅ = 0 := by
      by_cases hkj : k = j
      · subst k; rw [pair,V.cut_self]; rfl
      by_cases hkA : k ∈ A
      · refine split_zero (a := V.pair ω j i ∅) fun α β h => ?_
        have b := best (V.mix (Ne.symm hk) h) fun l hl => by
          rw [V.mix_other _ h (by rintro rfl; exact hl hi) (by rintro rfl; exact hl hkA),hV l hl]
        rw [pswap,pswap V,norm_neg,norm_neg,pair,
          cut_congr (V.mix_other (Ne.symm hk) h (Ne.symm hij) (Ne.symm hkj)),V.mix_first] at b
        exact b
      · rw [pswap,pair,hA' k hkA,cz]; simp
    let c := V.pair ω i j ∅
    let e2 := create (V.vec i) (create (V.vec j) (vacuum : State ι))
    let ω' := ω + (-c) • e2
    have de1 : Degree 1 (create (V.vec j) (vacuum : State ι)) := create_deg vac_deg _
    have de : Degree 2 e2 := create_deg de1 _
    have dω : Degree 2 ω' := by
      intro s hs
      simp [ω',hω s hs,de s hs]
    have vz (l : ι) : V.cut l (vacuum : State ι) = 0 := V.cut_zero l vac_deg
    have cute (l : ι) : V.cut l e2 = (if l = i then create (V.vec j) vacuum else 0) -
        create (V.vec i) (if l = j then vacuum else 0) := by
      unfold e2
      rw [V.cut_create,V.cut_create,vz,create_zero,sub_zero]
    have hi1 : V.cut i ω = c • create (V.vec j) vacuum :=
      V.one_support (V.deg hω i) r1
    have hj1 : V.cut j ω = (-c) • create (V.vec i) vacuum := by
      have h := V.one_support (V.deg hω j) r2
      change _ = V.pair ω j i ∅ • _ at h
      rw [h,pswap]
    have hz (l : ι) (hl : l ∉ (A.erase i).erase j) : V.cut l ω' = 0 := by
      unfold ω'
      rw [V.plus,V.scale,cute]
      by_cases li : l = i
      · subst l
        rw [if_pos rfl,if_neg hij,create_zero,sub_zero,hi1,neg_smul,add_neg_cancel]
      by_cases lj : l = j
      · subst l
        rw [if_neg (Ne.symm hij),if_pos rfl,zero_sub,smul_neg,hj1,neg_smul,neg_neg,
          neg_add_cancel]
      have : l ∉ A := fun h => hl (mem_erase.mpr ⟨lj,mem_erase.mpr ⟨li,h⟩⟩)
      rw [if_neg li,if_neg lj,create_zero,sub_zero,smul_zero,add_zero,hA' l this]
    have ca : ((A.erase i).erase j).card = A.card-2 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hij,hj⟩),card_erase_of_mem hi]; omega
    obtain ⟨W,hW,f,g,w,fi,gi,fg,fA,gA,he⟩ := ih V dω ((A.erase i).erase j) hz
      (by omega) (by omega)
    have wi : W.vec i = V.vec i := hW i (by simp)
    have wj : W.vec j = V.vec j := hW j (by simp)
    have ne (l : ι) (hl : l ∈ (A.erase i).erase j) : l ≠ j ∧ l ≠ i ∧ l ∈ A := by
      simpa only [mem_erase,ne_eq] using hl
    refine ⟨W,?_,Fin.cons i f,Fin.cons j g,Fin.cons c w,?_,?_,?_,?_,?_,?_⟩
    · intro l hl
      rw [hW l (fun h => hl (ne l h).2.2),hV l hl]
    · exact Fin.cons_injective_iff.mpr ⟨by rintro ⟨m,hm⟩; exact (ne _ (fA m)).2.1 hm,fi⟩
    · exact Fin.cons_injective_iff.mpr ⟨by rintro ⟨m,hm⟩; exact (ne _ (gA m)).1 hm,gi⟩
    · intro a b
      refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b
      · simpa using hij
      · simpa using Ne.symm (ne _ (gA b)).2.1
      · simpa using (ne _ (fA a)).1
      · simpa using fg a b
    · intro a
      refine Fin.cases ?_ (fun a => ?_) a
      · simpa using hi
      · simpa using (ne _ (fA a)).2.2
    · intro a
      refine Fin.cases ?_ (fun a => ?_) a
      · simpa using hj
      · simpa using (ne _ (gA a)).2.2
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ,wi,wj,← he]
      change ω = c • e2 + (ω+(-c) • e2)
      rw [neg_smul]
      abel

end Frame
end
end B26.Fock
