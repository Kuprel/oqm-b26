import Moments
import PairStability

/-! Removing the most occupied orbital from an extremal three-form. The
remaining two-form has nearly equal weights, and the three-form is then too
mixed for the moment inequalities. -/
namespace B26.Color.ThreeSharp
open Finset B26.Fock
open scoped ComplexConjugate
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι]
variable {b c p q : ℕ} {x y t u v : State ι} {D : ℝ} {e : ι}

/-- The component avoiding one orbital. -/
def bare (e : ι) (t : State ι) : State ι := ann e (cre e t)

omit [Fintype ι] in
lemma ann_twice (e : ι) (t : State ι) : ann e (ann e t) = 0 := by
  funext s
  by_cases h : e ∈ s <;> simp [ann,h]

omit [Fintype ι] in
lemma ann_swap (i j : ι) (t : State ι) (h : i ≠ j) : ann i (cre j t) = -cre j (ann i t) := by
  have e := car_index i j t
  rw [if_neg h] at e
  exact eq_neg_of_add_eq_zero_left e

omit [Fintype ι] in
lemma bare_deg (ht : Degree p t) (e : ι) : Degree p (bare e t) := ann_deg (cre_deg ht e) e

lemma bare_sq (e : ι) (t : State ι) : Fock.sq (bare e t) = Fock.sq t - Fock.sq (ann e t) :=
  (ann_cre_sq e t).trans (sq_cre e t)

omit [Fintype ι] in
lemma ann_neg (i : ι) (t : State ι) : ann i (-t) = -ann i t := by
  rw [← neg_one_smul ℂ t,ann_scale,neg_one_smul]

lemma ann_bare {i : ι} (hi : i ≠ e) (t : State ι) : ann i (bare e t) = bare e (ann i t) := by
  unfold bare
  rw [eq_neg_of_add_eq_zero_left (ann_anti i e (cre e t)),ann_swap i e t hi,ann_neg,neg_neg]

lemma ann_bare_le (i : ι) (t : State ι) : Fock.sq (ann i (bare e t)) ≤ Fock.sq (ann i t) := by
  by_cases hi : i = e
  · subst i
    rw [bare,ann_twice,(sq_zero_iff _).mpr rfl]
    exact sq_nn _
  · rw [ann_bare hi,bare_sq]
    linarith only [sq_nn (ann e (ann i t))]

omit [Fintype ι] in
lemma cre_bare (e : ι) (t : State ι) : cre e (bare e t) = cre e t := by
  have h := car_index e e (cre e t)
  rw [cre_twice,if_pos rfl] at h
  have z : ann e (0:State ι) = 0 := by funext s; simp [ann]
  rwa [z,zero_add] at h

lemma innerC_cre' (i : ι) (x y : State ι) : innerC x (cre i y) = innerC (ann i x) y := by
  rw [← innerC_flip,innerC_cre,innerC_flip]

lemma inner_split (e : ι) (u v : State ι) :
    innerC u v = innerC (ann e u) (ann e v) + innerC (bare e u) (bare e v) := by
  have h := congrArg (fun z => innerC z v) (car_index e e u)
  simp only [if_true,innerC_add,innerC_cre] at h
  have a : innerC (bare e u) (bare e v) = innerC (ann e (cre e u)) v := by
    unfold bare
    rw [← innerC_cre,show cre e (ann e (cre e u)) = cre e u from cre_bare e u,innerC_cre',]
  rw [a,← h]
  ring

lemma tr_swap (u v : State ι) : tr u v = tr v u := by
  unfold tr
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

lemma tr_scale (r : ℝ) (u v : State ι) : tr (r • u) v = ((r^2:ℝ):ℂ)*tr u v := by
  have h (i : ι) : ann i (r • u) = (r:ℂ) • ann i u := by
    rw [← Complex.coe_smul,ann_scale]
  simp only [tr,h,innerC_smul,innerC_smul',Complex.conj_ofReal,mul_sum]
  push_cast
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- The squared one-body matrix in blocks for one distinguished orbital. -/
lemma purity_split (hy : Degree 3 y) (hd : Diagonal y) (e : ι) :
    firstMoment y y = (load y e)^2 + (tr (ann e y) (ann e y)).re +
      2*(tr (bare e y) (ann e y)).re + (tr (bare e y) (bare e y)).re := by
  have i0 (z : State ι) : innerC 0 z = 0 := by simp [innerC]
  have g (i j : ι) : innerC (ann i (ann e y)) (ann j (ann e y)) +
      innerC (ann i (bare e y)) (ann j (bare e y)) =
      if i = j then (if i = e then 0 else (load y i:ℂ)) else 0 := by
    by_cases hi : i = e
    · subst i
      rw [ann_twice,bare,ann_twice,i0,i0]
      simp
    by_cases hj : j = e
    · subst j
      rw [ann_twice,bare,ann_twice,← innerC_flip,i0,← innerC_flip,i0]
      simp [hi]
    have s := inner_split e (ann i y) (ann j y)
    rw [ann_bare hi,ann_bare hj,eq_neg_of_add_eq_zero_left (ann_anti i e y),
      eq_neg_of_add_eq_zero_left (ann_anti j e y),show innerC (-ann e (ann i y))
        (-ann e (ann j y)) = innerC (ann e (ann i y)) (ann e (ann j y)) by simp [innerC],← s]
    by_cases hij : i = j
    · subst j
      rw [if_pos rfl,if_neg hi,innerC_self]; rfl
    · rw [if_neg hij,hd i j hij]
  have total : tr (ann e y) (ann e y) + 2*tr (bare e y) (ann e y) + tr (bare e y) (bare e y) =
      ((∑ i, if i = e then 0 else (load y i)^2 : ℝ):ℂ) := by
    have a : tr (ann e y) (ann e y) + tr (ann e y) (bare e y) + tr (bare e y) (ann e y) +
        tr (bare e y) (bare e y) = ∑ i, ∑ j,
        (innerC (ann i (ann e y)) (ann j (ann e y)) +
          innerC (ann i (bare e y)) (ann j (bare e y))) *
        (innerC (ann j (ann e y)) (ann i (ann e y)) +
          innerC (ann j (bare e y)) (ann i (bare e y))) := by
      simp only [tr,← sum_add_distrib]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    rw [tr_swap (ann e y) (bare e y)] at a
    rw [show tr (ann e y) (ann e y) + 2*tr (bare e y) (ann e y) + tr (bare e y) (bare e y) =
      tr (ann e y) (ann e y) + tr (bare e y) (ann e y) + tr (bare e y) (ann e y) +
        tr (bare e y) (bare e y) by ring,a]
    simp only [g]
    push_cast
    refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · by_cases hie : i = e <;> simp [hie,pow_two]
    · intro j _ hj
      simp [Ne.symm hj]
  have r := congrArg Complex.re total
  simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.re_ofNat,Complex.im_ofNat,
    zero_mul,sub_zero] at r
  rw [diagonal_moment hy hd,mean_ann]
  have s : ∑ i, load y i*Fock.sq (ann i y) = (load y e)^2 +
      ∑ i, if i = e then 0 else (load y i)^2 := by
    rw [← add_sum_erase _ _ (mem_univ e),← add_sum_erase (s:=univ)
      (f:=fun i => if i = e then 0 else (load y i)^2) (mem_univ e),if_pos rfl,zero_add]
    congr 1
    · exact (pow_two _).symm
    · refine sum_congr rfl fun i hi => ?_
      rw [if_neg (ne_of_mem_erase hi)]
      exact (pow_two _).symm
  rw [s]
  linarith only [r]

/-- Keep only the part of the overlap using the distinguished orbital. -/
lemma moment_lower (y : State ι) (e : ι) (t : State ι) :
    cutOverlap t (ann e y) ≤ firstMoment y t := by
  let G (i j : ι) := Fock.sq (rightCut (ann j (ann i y)) t)
  have m : 2*firstMoment y t = ∑ i, ∑ j, G i j := by
    simp only [firstMoment,ordered,← cut_adjoint,G,Fock.sq]
    ring
  have sym (i j : ι) : G i j = G j i := by
    unfold G
    rw [eq_neg_of_add_eq_zero_left (ann_anti j i y),← neg_one_smul ℝ,scaleCut,sq_scale]
    norm_num
  have z : G e e = 0 := by
    unfold G
    rw [ann_twice]
    exact (sq_zero_iff _).mpr (by funext s; simp [rightCut])
  have a : ∑ j, G e j = 0 + ∑ i ∈ univ.erase e, G i e := by
    rw [← add_sum_erase _ _ (mem_univ e),z]
    exact congrArg _ (sum_congr rfl fun i _ => sym e i)
  have l : ∑ i ∈ univ.erase e, G i e ≤ ∑ i ∈ univ.erase e, ∑ j, G i j :=
    sum_le_sum fun i _ => single_le_sum (f:=fun j => G i j) (fun _ _ => sq_nn _) (mem_univ e)
  rw [← add_sum_erase _ _ (mem_univ e)] at m
  change ∑ j, G e j ≤ _
  linarith only [m,a,l]

lemma moment_project (hy : Degree 3 y) (hd : Diagonal y) (e : ι) (t : State ι) :
    load y e*Fock.sq (ann e t) + cutOverlap (bare e t) (ann e y) ≤ firstMoment y t := by
  have h := moment_lower y e (bare e t)
  rw [diagonal_moment hy hd,mean_ann,← add_sum_erase _ _ (mem_univ e),bare,ann_twice,
    (sq_zero_iff _).mpr rfl,mul_zero,zero_add] at h
  rw [diagonal_moment hy hd,mean_ann,← add_sum_erase _ _ (mem_univ e)]
  have l := sum_le_sum (s:=univ.erase e) fun i _ =>
    mul_le_mul_of_nonneg_left (ann_bare_le (e:=e) i t) (sq_nn (ann i y))
  change _ ≤ ∑ i ∈ univ.erase e, load y i*Fock.sq (ann i t) at l
  change _ ≤ ∑ i ∈ univ.erase e, Fock.sq (ann i y)*Fock.sq (ann i (bare e t)) at h
  change cutOverlap (bare e t) (ann e y) ≤ _ at h
  linarith only [h,l]

lemma unit_part (ht : Degree p t) (hp : 0 < Fock.sq t) (h0 : ann e t = 0) :
    ∃ u : State ι, Degree p u ∧ Fock.sq u = 1 ∧ ann e u = 0 ∧
      t = Real.sqrt (Fock.sq t) • u := by
  obtain ⟨u,hu,nu,e1⟩ := normalized ht (fun h => by
    rw [h,(sq_zero_iff _).mpr rfl] at hp
    exact lt_irrefl _ hp)
  refine ⟨u,hu,nu,?_,e1⟩
  rw [e1,← Complex.coe_smul,ann_scale] at h0
  exact (smul_eq_zero.mp h0).resolve_left
    (by exact_mod_cast (Real.sqrt_pos_of_pos hp).ne')

lemma cut_unit (i : ι) (t : State ι) : rightCut (cre i vacuum) t = ann i t := by
  apply ext_ip
  intro w
  rw [cut_adjoint,cre_wedge_l,adjoint,wedge_empty vac_deg]
  simp [vacuum]

lemma tr_unit (i : ι) (t : State ι) : tr (cre i vacuum) t = (Fock.sq (ann i t):ℂ) := by
  have a (k : ι) : ann k (cre i (vacuum : State ι)) = if k = i then vacuum else 0 := by
    have h := car_index k i (vacuum : State ι)
    have z : cre i (0:State ι) = 0 := by funext s; simp [cre]
    rwa [vac_ann,z,add_zero] at h
  unfold tr
  rw [sum_eq_single_of_mem i (mem_univ _),sum_eq_single_of_mem i (mem_univ _)]
  · rw [a,if_pos rfl,innerC_self,innerC_self,vac_sq]; simp
  · intro j _ hj
    rw [a j,if_neg hj]; simp [innerC]
  · intro k _ hk
    simp [a k,hk,innerC]

lemma cut_bound {B : ℝ} (hb : 0 ≤ B) (hB : Bound ι p q B) (hu : Degree p u)
    (ht : Degree (p+q) t) : Fock.sq (rightCut u t) ≤ B*Fock.sq u*Fock.sq t := by
  let r := rightCut u t
  have hr : Degree q r := rightCut_degree hu ht
  have h := ip_sq (wedge u r) t
  rw [← cut_adjoint] at h
  change (Fock.sq r)^2 ≤ _ at h
  have g := h.trans (mul_le_mul_of_nonneg_right (hB u r hu hr) (sq_nn t))
  change Fock.sq r ≤ _
  rcases (sq_nn r).eq_or_lt with h0|h0
  · rw [← h0]
    exact mul_nonneg (mul_nonneg hb (sq_nn _)) (sq_nn _)
  · apply le_of_mul_le_mul_right _ h0
    linarith only [g]

omit [LinearOrder ι] in
lemma innerC_real (r : ℝ) (u v : State ι) : innerC (r • u) v = (r:ℂ)*innerC u v := by
  rw [← Complex.coe_smul,innerC_smul,Complex.conj_ofReal]

/-- The product of the other two states determines the three-form. -/
lemma product_star (h : Top b c y x D) (hv : Degree 3 v) :
    Fock.sq (wedge (wedge x (third x y)) v) = Fock.sq (wedge y x)*‖innerC y v‖^2 := by
  have hf := h.positive
  have dim := h.dim'
  have hs (r : ℝ) (z : State ι) : holes (r • z) = r • holes z := by
    funext s
    simp only [holes,Pi.smul_apply,Complex.real_smul,map_mul,Complex.conj_ofReal]
    ring
  have flip : third x y = ((-1:ℝ)^((2*b+1)*3)) • third y x := by
    unfold third
    rw [wedge_swap h.dy h.dx,sign_sq,hs,smul_comm]
  have top : wedge v (holes y) univ = innerC y v := by
    rw [wedge,powerset_univ,innerC]
    refine sum_congr rfl fun s _ => ?_
    rw [← compl_eq_univ_sdiff,holes,compl_compl]
    have hh : sign s sᶜ * sign s sᶜ = 1 := by
      simp [sign,← prod_mul_distrib,phase_sq]
    linear_combination (v s*conj (y s))*hh
  have dh : Degree (2*b+1+2*c) (holes y) := holes_degree (by omega) h.dx
  have full : Fock.sq (wedge v (holes y)) = ‖innerC y v‖^2 := by
    rw [sq_eq,sum_eq_single_of_mem univ (mem_univ _),top]
    intro s _ hs
    rw [wedge_deg hv dh s (by
      have := card_lt_card (ssubset_univ_iff.mpr hs)
      rw [card_univ] at this
      omega)]
    simp
  rw [flip,wedge_singleR,wedge_singleL,sign_sq,h.toMaximizes.third_product dim,wedge_singleL,
    sq_scale,Real.sq_sqrt (sq_nn _),swap_energy dh hv,full]

lemma single_occupations (h : Top b c y x D) (i : ι) :
    load y i + Fock.sq (ann i x) + Fock.sq (ann i (third x y)) = 1 := by
  have hm := h.toMaximizes
  have hq : 0 < Fock.sq (wedge x y) := by rw [hm.swapped_sq]; exact h.positive
  have hu : Degree 1 (cre i (vacuum : State ι)) := cre_deg vac_deg i
  have g : Fock.sq (rightCut (cre i vacuum) y) + Fock.sq (rightCut (cre i vacuum) x) +
      Fock.sq (rightCut (cre i vacuum) (third x y)) = Fock.sq (cre i (vacuum : State ι)) := by
    rw [third,rightCut_scale,sq_scale,cut_holes (wedge_deg h.dy h.dx),holes_sq,
      swap_energy (wedge_deg h.dy h.dx) hu,single_order hu,hm.swap.single hu,
      inv_pow,Real.sq_sqrt hq.le]
    field_simp
    ring
  simp only [cut_unit] at g
  rw [sq_cre,vac_ann,(sq_zero_iff _).mpr rfl,vac_sq,sub_zero] at g
  exact g

/-- No triple can exceed the proposed largest ratio. -/
theorem Top.contra (h : Top b c y x D) (hd : Diagonal y) : False := by
  obtain ⟨hb3,hc2,hbc⟩ := h.large_range
  have r := h.range
  have hb := r.bpos
  have hc := r.cpos
  have hm := h.toMaximizes
  have hf := h.positive
  obtain ⟨tb,tl,z0,z1,pz⟩ := h.controls hd
  have dh : Fintype.card ι = 2*b+1+3+2*c := by have := h.dim'; omega
  have hq : 0 < Fock.sq (wedge x y) := by rwa [hm.swapped_sq]
  have hzm := hm.swap.rotate dh hq
  let z := third x y
  let F := Fock.sq (wedge y x)
  have dz : Degree (2*c) z := hzm.dy
  have nz : Fock.sq z = 1 := hzm.ny
  have lsum : ∑ i, load y i = 3 := by
    have a := ann_trace h.dx
    rw [h.nx,mul_one] at a
    exact a.trans (by norm_num)
  have ne : (univ : Finset ι).Nonempty := by
    rw [← card_pos,card_univ,h.dim]; omega
  obtain ⟨e,_,he⟩ := exists_max_image univ (load y) ne
  have ne' : (univ.erase e).Nonempty := by
    rw [← card_pos,card_erase_of_mem (mem_univ _),card_univ,h.dim]; omega
  obtain ⟨o,ho,ho'⟩ := exists_max_image (univ.erase e) (load y) ne'
  have hoe : o ≠ e := (mem_erase.mp ho).1
  let μ := load y e
  let ν := load y o
  have hμ : 0 < μ := by
    by_contra! hn
    have a := sum_le_sum (s:=univ) fun i hi => (he i hi).trans hn
    rw [lsum] at a
    simp at a
    linarith only [a]
  let l := Fock.sq (ann e x)
  let n := Fock.sq (ann e z)
  have hl : 0 ≤ l := sq_nn _
  have hn : 0 ≤ n := sq_nn _
  have occ : μ+l+n = 1 := single_occupations h e
  let ε := 1-μ
  have hs : l+n = ε := by unfold ε; linarith only [occ]
  have l1 : Fock.sq (bare e x) = 1-l := by rw [bare_sq,h.ny]
  have n1 : Fock.sq (bare e z) = 1-n := by rw [bare_sq,nz]
  have y1 : Fock.sq (bare e y) = ε := by rw [bare_sq,h.nx]; rfl
  have pl : 0 < 1-l := by linarith only [occ,hμ,hn]
  have pn : 0 < 1-n := by linarith only [occ,hμ,hl]
  obtain ⟨ω,dω,nω,eω,sω⟩ := unit_part (e:=e) (ann_deg h.dx e) hμ (ann_twice e y)
  obtain ⟨α,dα,nα,eα,sα⟩ := unit_part (e:=e) (bare_deg h.dy e) (by rw [l1]; exact pl)
    (ann_twice e _)
  obtain ⟨ζ,dζ,nζ,eζ,sζ⟩ := unit_part (e:=e) (bare_deg dz e) (by rw [n1]; exact pn)
    (ann_twice e _)
  change ann e y = Real.sqrt μ • ω at sω
  rw [l1] at sα
  rw [n1] at sζ
  have prod : (1-l)*(1-n) = μ+l*n := by linear_combination -occ
  have pp : 0 < μ+l*n := by rw [← prod]; exact mul_pos pl pn
  let H := F*μ/(μ+l*n)
  have hH : 0 < H := div_pos (mul_pos hf hμ) pp
  have hh : H*(μ+l*n) = F*μ := div_mul_cancel₀ _ pp.ne'
  have star (η : State ι) (hη : Degree 2 η) :
      Fock.sq (wedge (wedge α ζ) (cre e η)) = H*‖innerC ω η‖^2 := by
    have g := product_star h (cre_deg hη e)
    have a : innerC y (cre e η) = (Real.sqrt μ:ℂ)*innerC ω η := by
      rw [innerC_cre',sω,innerC_real]
    have a' : ‖innerC y (cre e η)‖^2 = μ*‖innerC ω η‖^2 := by
      rw [a,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt hμ.le]
    have k : cre e (wedge x z) = cre e (wedge (bare e x) (bare e z)) := by
      rw [← cre_wedge_l,← cre_wedge_l,← cre_bare e x]
      exact skip (bare_deg h.dy e) e z
    have w : Fock.sq (wedge (wedge x z) (cre e η)) =
        (1-l)*(1-n)*Fock.sq (wedge (wedge α ζ) (cre e η)) := by
      rw [cre_wedge_r (wedge_deg h.dy dz),sign_sq,← cre_wedge_l,k,sα,sζ,wedge_singleL,
        wedge_singleR,creScale,creScale,wedge_singleL,wedge_singleL,sq_scale,sq_scale,
        Real.sq_sqrt pl.le,Real.sq_sqrt pn.le,cre_wedge_r (wedge_deg dα dζ),sign_sq,cre_wedge_l]
      ring
    change Fock.sq (wedge (wedge x z) (cre e η)) = F*_ at g
    rw [w,a',prod] at g
    apply mul_left_cancel₀ pp.ne'
    linear_combination g - ‖innerC ω η‖^2*hh
  have S := stable_of_product hb3 hc2 hbc h.dim dω dα dζ nω nα nζ eω eα eζ hH star
  obtain ⟨Hle,corr,W,W0,Wd,Wt,Wo,Wh⟩ := S
  obtain ⟨hε,gap⟩ := gap_control h.exceeds hh Hle hμ hs hl hH
  have hW : 4*μ*W ≤ ε^2 := (mul_le_mul_of_nonneg_left Wd (by positivity)).trans gap
  let τ := 1/((b:ℝ)+c+1)
  have hτ : τ ≤ 1/7 := one_div_le_one_div_of_le (by norm_num) r.sum
  have hμ1 : μ ≤ 1 := by linarith only [occ,hl,hn]
  have low : ε < 6/25 := by
    obtain ⟨w,w0,wle,wsq⟩ := Wo (cre o vacuum) (cre_deg vac_deg o) (by
      rw [sq_cre,vac_ann,(sq_zero_iff _).mpr rfl,vac_sq,sub_zero])
    rw [tr_unit,Complex.ofReal_re] at wle
    let A := Fock.sq (rightCut (ann e y) x)
    have hT : 0 < cutOverlap x y := r.tpos.trans_le tb
    have hA : A ≤ μ*cutOverlap x y := by
      have pb := pair_any (ι:=ι) (p:=2*b-1) (q:=2*c+3) (by have := h.dim; omega) (by omega)
      have e1 : yang 1 ((2*b-1)/2) ((2*c+3)/2) = base b c := by
        obtain ⟨k,rfl⟩ : ∃ k, b = k+1 := ⟨b-1,by omega⟩
        rw [show (2*(k+1)-1)/2 = k by omega,show (2*c+3)/2 = c+1 by omega,yang_single]
        unfold base
        push_cast
        ring_nf
      rw [e1] at pb
      have g := cut_bound r.tpos.le pb (ann_deg h.dx e) (t:=x) (by
        rw [show 2+(2*b-1) = 2*b+1 by omega]; exact h.dy)
      rw [h.ny,mul_one] at g
      refine g.trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left tb hμ.le
    have hM : ∑ i, load y i*Fock.sq (rightCut (ann i y) x) ≤ μ*A+ν*(cutOverlap x y-A) := by
      rw [← add_sum_erase _ _ (mem_univ e)]
      have s : cutOverlap x y-A = ∑ i ∈ univ.erase e, Fock.sq (rightCut (ann i y) x) := by
        unfold cutOverlap
        rw [← add_sum_erase _ _ (mem_univ e)]
        exact add_sub_cancel_left _ _
      rw [s,mul_sum]
      exact add_le_add le_rfl (sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_right (ho' i hi) (sq_nn _))
    have hν : ν ≤ μ*τ+μ*w+ε := by
      have a : ν = Fock.sq (ann e (ann o y)) + Fock.sq (bare e (ann o y)) := by
        rw [bare_sq]; unfold ν load; ring
      have a1 : Fock.sq (ann e (ann o y)) = μ*Fock.sq (ann o ω) := by
        rw [eq_neg_of_add_eq_zero_left (ann_anti e o y),sq_neg,sω,← Complex.coe_smul,ann_scale,
          Complex.coe_smul,sq_scale,Real.sq_sqrt hμ.le]
      have a2 : Fock.sq (bare e (ann o y)) ≤ ε := by
        rw [← ann_bare hoe,← y1]
        exact Pairing.ann_le _ _
      rw [a,a1]
      have a3 := mul_le_mul_of_nonneg_left wle hμ.le
      change _ ≤ μ*(τ+w) at a3
      linarith only [a2,a3]
    refine peak hT rfl hμ1 (he o (mem_univ _)) hM hA rfl tl hτ ?_ hν
    have a := mul_le_mul_of_nonneg_left wsq (sq_nonneg μ)
    have a' := mul_le_mul_of_nonneg_left hW hμ.le
    linarith only [a,a']
  have loss1 : loss ε ≤ 1+2*τ-firstMoment y y := by
    obtain ⟨θ,dθ,nθ,_,sθ⟩ := unit_part (e:=e) (bare_deg h.dx e) (by rw [y1]; exact hε)
      (ann_twice e _)
    rw [y1] at sθ
    obtain ⟨k,k1,k2⟩ := Wh θ dθ nθ
    refine purity_loss hτ hμ.le rfl hε.le low.le hW (H:=k) (by
      unfold τ
      convert k2 using 1 <;> ring) ?_
    rw [purity_split h.dx hd e,sω,sθ,tr_scale,tr_scale,tr_scale,tr_swap ω,tr_swap θ (_ • ω),
      tr_swap θ (_ • θ),tr_scale,tr_scale,tr_scale,tr_swap ω θ]
    have sm := self_three dθ nθ
    have se : 0 ≤ selfEnergy θ := sum_nonneg fun _ _ => sq_nn _
    have tt : (tr θ θ).re ≤ 3 := by
      rw [← moment_trace dθ,Complex.ofReal_re]
      linarith only [sm,se]
    simp only [Complex.re_ofReal_mul,Real.sq_sqrt hμ.le,Real.sq_sqrt hε.le]
    rw [Wt]
    have a1 := mul_le_mul_of_nonneg_left k1 (mul_nonneg hμ.le hε.le)
    have a2 := mul_le_mul_of_nonneg_left tt (mul_nonneg hε.le hε.le)
    change μ^2+_+_+_ ≤ _
    have e2 : 2/((b:ℝ)+c+1) = 2*τ := by unfold τ; ring
    rw [e2]
    linarith only [a1,a2]
  have zs : zbase b c-firstMoment y z ≤
      ε*(zbase b c+max (zbase b c-1) 0+target b c*ε/(2*b)) := by
    refine project_z r rfl hμ hn (by linarith only [hs,hl]) Hle gap hH ?_
    have g := moment_project h.dx hd e z
    have k : cutOverlap (bare e z) (ann e y) = (1-n)*(μ*(tr ζ ω).re) := by
      have a := overlap_trace (ann_deg h.dx e) (bare e z)
      rw [sζ,sω,tr_scale,tr_swap,tr_scale,tr_swap,Real.sq_sqrt pn.le,Real.sq_sqrt hμ.le,
        ← sω,← sζ] at a
      have a' := congrArg Complex.re a
      rwa [Complex.ofReal_re,Complex.re_ofReal_mul,Complex.re_ofReal_mul] at a'
    rw [k] at g
    change μ*n+_ ≤ _ at g
    have m := mul_le_mul_of_nonneg_left corr (mul_nonneg hμ.le pn.le)
    linarith only [g,m]
  refine contradiction r hε low z0 z1 zs pz ?_
  have e2 : 2/((b:ℝ)+c+1) = 2*τ := by unfold τ; ring
  rw [e2]
  exact loss1

end
end B26.Color.ThreeSharp
