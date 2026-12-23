import Pairs
import Traces
import ThreeSpread

/-! A two-form whose product with a given state is nearly optimal has almost
equal pair weights. This is the stability estimate used after deleting the
most occupied orbital of a three-form. -/
namespace B26.Color.ThreeSharp
open Finset B26.Fock
open scoped ComplexConjugate
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι]
variable {p q : ℕ} {α ζ ω : State ι} {e f g : ι}

lemma top_bound (hd : Fintype.card ι = p+q) {a b : State ι} (ha : Degree p a)
    (hb : Degree q b) : Fock.sq (wedge a b) ≤ Fock.sq a * Fock.sq b := by
  have h := (empty_bound (ι:=ι) q).swap.cycle (p:=p) (q:=q) (r:=0) hd zero_le_one
  simpa only [one_mul] using h a b ha hb

omit [Fintype ι] in
lemma cre_twice (f : ι) (u : State ι) : cre f (cre f u) = 0 := by
  have h := cre_index f f u
  funext s
  exact add_self_eq_zero.mp (congrFun h s)

lemma ann_cre_sq (f : ι) (u : State ι) : Fock.sq (ann f (cre f u)) = Fock.sq (cre f u) := by
  have h := sq_cre f (cre f u)
  rw [cre_twice,(sq_zero_iff _).mpr rfl] at h
  linarith only [h]

omit [Fintype ι] in
lemma skip {z : State ι} (hz : Degree p z) (f : ι) (u : State ι) :
    wedge (cre f z) u = wedge (cre f z) (ann f (cre f u)) := by
  have h := car_index f f u
  rw [if_pos rfl] at h
  have a : wedge (cre f z) (cre f (ann f u)) = 0 := by
    rw [cre_wedge_r (cre_deg hz f),cre_wedge_l,cre_twice,smul_zero]
  conv_lhs => rw [← h,wedge_ar,a,add_zero]

lemma cre_swap_sq (f g : ι) (u : State ι) :
    Fock.sq (cre f (cre g u)) = Fock.sq (cre g (cre f u)) := by
  rw [eq_neg_of_add_eq_zero_left (cre_index f g u),sq_neg]

lemma cre_le (i : ι) (x : State ι) : Fock.sq (cre i x) ≤ Fock.sq x := by
  linarith only [sq_cre i x,sq_nn (ann i x)]

omit [LinearOrder ι] in
lemma sign_sq (n : ℕ) (x : State ι) : Fock.sq (((-1:ℝ)^n) • x) = Fock.sq x := by
  rw [sq_scale,pow_right_comm,neg_sq,one_pow,one_pow,one_mul]

/-- A complementary coefficient is bounded by the two components that can
contribute to it. -/
lemma joint (hd : Fintype.card ι = p+q+3) (ha : Degree p α) (hz : Degree q ζ) (hfg : f ≠ g) :
    Fock.sq (wedge (wedge α ζ) (cre e (cre f (cre g vacuum)))) ≤
      Fock.sq (cre f (cre g α)) * Fock.sq (cre f (cre g ζ)) := by
  let β := cre f (cre g α)
  let u := cre e ζ
  have hβ : Degree (p+1+1) β := cre_deg (cre_deg ha g) f
  have hu : Degree (q+1) u := cre_deg hz e
  have sc (i : ι) (a : ℝ) (z : State ι) : cre i (a • z) = a • cre i z := creScale i a z
  have e1 : Fock.sq (wedge (wedge α ζ) (cre e (cre f (cre g vacuum)))) =
      Fock.sq (wedge β u) := by
    rw [cre_wedge_r (wedge_deg ha hz),cre_wedge_r (wedge_deg ha hz),
      cre_wedge_r (wedge_deg ha hz),vac_right,sc,sc,sc,sign_sq,sign_sq,sign_sq,
      cre_wedge_r hβ,sign_sq,cre_wedge_l,cre_wedge_l]
  let u' := ann f (cre f u)
  have hu' : Degree (q+1) u' := ann_deg (cre_deg hu f) f
  have e2 : Fock.sq (wedge β u) = Fock.sq (wedge β (ann g (cre g u'))) := by
    have s : β = (-1:ℝ) • cre g (cre f α) := by
      rw [neg_one_smul]; exact eq_neg_of_add_eq_zero_left (cre_index f g α)
    rw [show wedge β u = wedge β u' from skip (cre_deg ha g) f u,s,wedge_singleL,wedge_singleL,
      ← skip (cre_deg ha f) g u']
  rw [e1,e2]
  refine (top_bound (p:=p+1+1) (q:=q+1) (by omega) hβ (ann_deg (cre_deg hu' g) g)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (sq_nn _)
  rw [ann_cre_sq]
  have e3 : cre g u' = -ann f (cre g (cre f u)) := by
    have h := car_index f g (cre f u)
    rw [if_neg hfg,add_comm] at h
    exact eq_neg_of_add_eq_zero_left h
  rw [e3,sq_neg]
  refine (Pairing.ann_le f _).trans ?_
  rw [cre_swap_sq g f]
  have e4 : Fock.sq (cre f (cre g u)) = Fock.sq (cre e (cre f (cre g ζ))) := by
    have a : cre g u = (-1:ℝ) • cre e (cre g ζ) := by
      rw [neg_one_smul]; exact eq_neg_of_add_eq_zero_left (cre_index g e ζ)
    rw [a,sc,sq_scale,cre_swap_sq f e]
    norm_num
  rw [e4]
  exact cre_le _ _

lemma whole (hd : Fintype.card ι = p+q+3) (ho : Degree 2 ω) (ha : Degree p α)
    (hz : Degree q ζ) :
    Fock.sq (wedge (wedge α ζ) (cre e ω)) ≤ Fock.sq (wedge ω α) * Fock.sq ζ := by
  rw [swap_energy (wedge_deg ha hz) (cre_deg ho e),cre_wedge_l,← wedge_assoc ho,← cre_wedge_l]
  exact (top_bound (p:=2+p+1) (q:=q) (by omega) (cre_deg (wedge_deg ho ha) e) hz).trans
    (mul_le_mul_of_nonneg_right (cre_le _ _) (sq_nn _))

lemma pair_scalar {k j H C π φ r : ℝ} (hk : 0 < k) (hj : 0 < j)
    (h1 : H ≤ (k+1)*π) (h2 : 2*π ≤ 2-C) (h3 : r ≤ (j+2)*φ) (h4 : 2*φ ≤ C)
    (h5 : H ≤ 1-C+r) :
    H ≤ target k j ∧ 2*k/(k+j+1)-2*(target k j-H)/j ≤ C := by
  have a : H ≤ 1+j*C/2 := by nlinarith only [h3,h5,mul_le_mul_of_nonneg_left h4 (by linarith : 0 ≤ j+2)]
  have b : H ≤ (k+1)*(1-C/2) := by nlinarith only [h1,mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ k+1)]
  constructor
  · unfold target
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left b hj.le,mul_le_mul_of_nonneg_left a
      (by linarith : 0 ≤ k+1)]
  · have e : 2*k/(k+j+1)-2*(target k j-H)/j = 2*(H-1)/j := by
      unfold target
      field_simp
      ring
    rw [e,div_le_iff₀ hj]
    linarith only [a]

/-- The conclusions about a nearly optimal two-form, with no reference to
its pair coordinates. -/
structure Stable (ω ζ : State ι) (b c H : ℝ) : Prop where
  le : H ≤ target b c
  corr : zbase b c - 2*(target b c-H)/b ≤ (tr ζ ω).re
  spread : ∃ W, 0 ≤ W ∧ W ≤ (target b c-H)/H ∧ (tr ω ω).re = 2/(b+c+1)+2*W ∧
    (∀ v : State ι, Degree 1 v → Fock.sq v = 1 →
      ∃ r, 0 ≤ r ∧ (tr v ω).re ≤ 1/(b+c+1)+r ∧ r^2 ≤ W) ∧
    ∀ θ : State ι, Degree 3 θ → Fock.sq θ = 1 →
      ∃ h, (tr θ ω).re ≤ h ∧ (h-3/(b+c+1))^2 ≤ (5-9/(b+c+1))*W

namespace Pairing
variable {s : ℕ} (Q : Pairing ι s) (w : Fin s → ℂ)

lemma load_sum {t : State ι} (ht : Degree p t) :
    ∑ i, Q.load i t ≤ p*Fock.sq t := by
  rw [← ann_trace ht]
  have d : Disjoint (univ.image Q.f) (univ.image Q.g) := by
    rw [disjoint_left]
    intro a ha hb
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,hj⟩ := mem_image.mp hb
    exact Q.fg i j hj.symm
  have h : ∑ l ∈ univ.image Q.f ∪ univ.image Q.g, Fock.sq (ann l t) = ∑ i, Q.load i t := by
    rw [sum_union d,sum_image Q.hf.injOn,sum_image Q.hg.injOn,← sum_add_distrib]
    rfl
  rw [← h]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nn _

theorem stable {b c : ℕ} (hs : s = b+c+1) (hb : 3 ≤ b) (hc : 2 ≤ c) (hbc : 6 ≤ b+c)
    (hd : Fintype.card ι = 2*s+2)
    (hf : ∀ i, Q.f i ≠ e) (hg : ∀ i, Q.g i ≠ e)
    (ha : Degree (2*b+1) α) (hz : Degree (2*c) ζ)
    (na : Fock.sq α = 1) (nz : Fock.sq ζ = 1) (ea : ann e α = 0) (ez : ann e ζ = 0)
    (nw : ∑ i, ‖w i‖^2 = 1) {H : ℝ} (hH : 0 < H)
    (h1 : ∀ i, H*‖w i‖^2 ≤ Q.void i α*Q.void i ζ)
    (h2 : H ≤ Fock.sq (wedge (Q.form w) α)) (h3 : H ≤ Fock.sq (wedge (Q.form w) ζ)) :
    Stable (Q.form w) ζ b c H := by
  let ρ (i : Fin s) := ‖w i‖^2
  have ρn (i : Fin s) : 0 ≤ ρ i := sq_nonneg _
  have hb0 : (0:ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hc0 : (0:ℝ) < c := by exact_mod_cast (by omega : 0 < c)
  have sr : (s:ℝ) = b+c+1 := by rw [hs]; push_cast; ring
  have s7 : (7:ℝ) ≤ s := by exact_mod_cast (by omega : 7 ≤ s)
  have fs : Fock.sq (Q.form w) = 1 := (Q.form_sq w).trans nw
  have trace (t : State ι) : (tr t (Q.form w)).re = ∑ i, ρ i*Q.load i t := by
    rw [Q.tr_form w t,Complex.ofReal_re]
  have over (t : State ι) : cutOverlap t (Q.form w) = ∑ i, ρ i*Q.load i t := by
    rw [← trace,← overlap_trace (Q.form_deg w),Complex.ofReal_re]
  have pv (t : State ι) (nt : Fock.sq t = 1) :
      2*∑ i, ρ i*Q.void i t ≤ 2-∑ i, ρ i*Q.load i t := by
    have a := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left (Q.void_le i t) (ρn i)
    rw [nt] at a
    simp only [mul_sub,sum_sub_distrib,← sum_mul] at a
    rw [show ∑ i, ρ i = 1 from nw] at a
    rw [mul_sum]
    simp only [mul_left_comm (2:ℝ)]
    linarith only [a]
  have pf (t : State ι) : 2*∑ i, ρ i*Q.full i t ≤ ∑ i, ρ i*Q.load i t := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (Q.full_le i t) (ρn i)
  have A := pair_scalar (k:=b) (j:=c) (C:=∑ i, ρ i*Q.load i α) hb0 hc0
    (by have h := h2.trans (Q.wedge_energy w (m:=b+1) ha (by omega)); push_cast at h; exact h)
    (pv α na)
    (by have h := Q.cut_energy w (m:=c+2) ha ea hf hg (by omega); push_cast at h; exact h)
    (pf α) (by
      rw [two_order (Q.form_deg w),fs,na,over] at h2
      linarith only [h2])
  have Z := pair_scalar (k:=c) (j:=b) (C:=∑ i, ρ i*Q.load i ζ) hc0 hb0
    (by have h := h3.trans (Q.wedge_energy w (m:=c+1) hz (by omega)); push_cast at h; exact h)
    (pv ζ nz)
    (by have h := Q.cut_energy w (m:=b+2) hz ez hf hg (by omega); push_cast at h; exact h)
    (pf ζ) (by
      rw [two_order (Q.form_deg w),fs,nz,over] at h3
      linarith only [h3])
  have ts : target (c:ℝ) b = target b c := by unfold target; ring_nf
  rw [ts,show (c:ℝ)+b+1 = b+c+1 by ring] at Z
  let W := ∑ i, (ρ i-1/(s:ℝ))^2
  let δ := target (b:ℝ) c-H
  have hδ : 0 ≤ δ := sub_nonneg.mpr A.1
  have va : ∑ i, ρ i*Q.void i α ≤ ((c:ℝ)+1)/s+δ/c := by
    have e : ((c:ℝ)+1)/s+δ/c = 1-(2*b/(b+c+1)-2*δ/c)/2 := by rw [sr]; field_simp; ring
    rw [e]; linarith only [pv α na,A.2]
  have vz : ∑ i, ρ i*Q.void i ζ ≤ ((b:ℝ)+1)/s+δ/b := by
    have e : ((b:ℝ)+1)/s+δ/b = 1-(2*c/(b+c+1)-2*δ/b)/2 := by rw [sr]; field_simp; ring
    rw [e]; linarith only [pv ζ nz,Z.2]
  have hW : W ≤ δ/H := by
    have card : ((univ : Finset (Fin s)).card:ℝ) = s := by simp
    rcases le_or_gt c b with hle|hlt
    · have fac := spread_factor (u:=b) (v:=c) hb0 (by exact_mod_cast hc) (by exact_mod_cast hle)
        (by rw [← sr]; exact s7)
        (by rcases (show c = 2 ∨ 3 ≤ c by omega) with h|h
            · left; exact_mod_cast h
            · right; exact_mod_cast h)
        (by rcases (show b = 3 ∨ 4 ≤ b by omega) with h|h
            · left; exact_mod_cast h
            · right; exact_mod_cast h)
      rw [← sr] at fac
      exact spread univ ρ (fun i => Q.void i α) (fun i => Q.void i ζ) hb0 hc0 sr card hH rfl hδ
        fac (fun i _ => ρn i) (fun i _ => Q.void_nn i ζ)
        (fun i _ => (Q.void_le_one i ζ).trans nz.le) (fun i _ => h1 i) nw va vz
    · have fac := spread_factor (u:=c) (v:=b) hc0 (by exact_mod_cast (by omega : 2 ≤ b))
        (by exact_mod_cast hlt.le) (by linarith only [sr,s7])
        (Or.inr (by exact_mod_cast hb)) (Or.inr (by exact_mod_cast (by omega : 4 ≤ c)))
      have sr' : (s:ℝ) = c+b+1 := by rw [sr]; ring
      rw [← sr'] at fac
      exact spread univ ρ (fun i => Q.void i ζ) (fun i => Q.void i α) hc0 hb0 sr' card hH
        (by rw [ts]) hδ fac (fun i _ => ρn i) (fun i _ => Q.void_nn i α)
        (fun i _ => (Q.void_le_one i α).trans na.le)
        (fun i _ => (h1 i).trans_eq (mul_comm _ _)) nw vz va
  have s0 : (0:ℝ) < s := by linarith only [s7]
  have dsum : ∑ i, (ρ i-1/(s:ℝ)) = 0 := by
    rw [sum_sub_distrib,show ∑ i, ρ i = 1 from nw]
    simp [s0.ne']
  have ne : (univ : Finset (Fin s)).Nonempty := ⟨⟨0,by omega⟩,mem_univ _⟩
  obtain ⟨m,_,hm⟩ := exists_max_image univ ρ ne
  have ne2 : (univ.erase m : Finset (Fin s)).Nonempty := by
    rw [← card_pos,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]; omega
  obtain ⟨n,hn,hn'⟩ := exists_max_image (univ.erase m) ρ ne2
  have hnm : n ≠ m := (mem_erase.mp hn).1
  refine ⟨A.1,?_,W,sum_nonneg fun _ _ => sq_nonneg _,hW,?_,?_,?_⟩
  · rw [trace]
    exact Z.2
  · rw [trace]
    simp only [Q.form_load]
    have ex (i : Fin s) : (ρ i-1/(s:ℝ))^2 = ρ i*ρ i-(2/s)*ρ i+1/(s:ℝ)^2 := by ring
    have h : W = ∑ i, ρ i*ρ i-1/s := by
      unfold W
      simp only [ex,sum_add_distrib,sum_sub_distrib,← mul_sum]
      rw [show ∑ i, ρ i = 1 from nw]
      simp
      field_simp
      ring
    rw [h,← sr]
    simp only [mul_left_comm _ (2:ℝ),← mul_sum]
    change 2*∑ i, ρ i*ρ i = _
    ring
  · intro v hv nv
    refine ⟨ρ m-1/s,?_,?_,single_le_sum (f:=fun i => (ρ i-1/(s:ℝ))^2)
      (fun _ _ => sq_nonneg _) (mem_univ m)⟩
    · have h := sum_le_sum (s:=univ) hm
      rw [show ∑ i, ρ i = 1 from nw] at h
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
      rw [sub_nonneg,div_le_iff₀ s0]
      linarith only [h]
    · rw [trace,← sr,add_sub_cancel]
      have h := sum_le_sum (s:=univ) fun i hi => mul_le_mul_of_nonneg_right (hm i hi) (Q.load_nn i v)
      rw [← mul_sum] at h
      have l := Q.load_sum hv
      rw [nv] at l
      refine h.trans ((mul_le_mul_of_nonneg_left l (ρn m)).trans_eq (by simp))
  · intro θ hθ nθ
    refine ⟨2*ρ m+ρ n,?_,?_⟩
    · rw [trace,← add_sum_erase _ _ (mem_univ m)]
      have l := Q.load_sum hθ
      rw [nθ,← add_sum_erase _ _ (mem_univ m)] at l
      have h := sum_le_sum (s:=univ.erase m) fun i hi =>
        mul_le_mul_of_nonneg_right (hn' i hi) (Q.load_nn i θ)
      rw [← mul_sum] at h
      have t2 := Q.load_le m θ
      rw [nθ] at t2
      have o := hm n (mem_univ n)
      push_cast at l
      nlinarith only [h,mul_le_mul_of_nonneg_left l (ρn n),
        mul_nonneg (sub_nonneg.mpr o) (sub_nonneg.mpr t2)]
    · let k (i : Fin s) : ℝ := (if i = m then 2 else 0)+(if i = n then 1 else 0)
      have cs := sum_mul_sq_le_sq_mul_sq univ (fun i => ρ i-1/(s:ℝ)) (fun i => k i-3/s)
      have e1 : ∑ i, (ρ i-1/(s:ℝ))*(k i-3/s) = 2*ρ m+ρ n-3/s := by
        simp only [mul_sub,sum_sub_distrib,← sum_mul,dsum,zero_mul,sub_zero]
        unfold k
        simp only [mul_add,mul_ite,mul_zero,mul_one,sum_add_distrib,sum_ite_eq',mem_univ,if_true]
        ring
      have e2 : ∑ i, (k i-3/(s:ℝ))^2 = (5:ℝ)-9/(s:ℝ) := by
        have ex (i : Fin s) : (k i-3/(s:ℝ))^2 =
            ((if i = m then 4-12/(s:ℝ) else 0)+(if i = n then 1-6/(s:ℝ) else 0))+9/(s:ℝ)^2 := by
          unfold k
          by_cases a : i = m
          · subst i; simp only [if_true,if_neg (Ne.symm hnm)]; ring
          · by_cases b : i = n
            · subst i; simp only [if_true,if_neg hnm]; ring
            · simp only [if_neg a,if_neg b]; ring
        simp only [ex,sum_add_distrib,sum_ite_eq',mem_univ,if_true]
        simp
        field_simp
        ring
      rw [e1,e2] at cs
      rw [← sr]
      exact cs.trans_eq (mul_comm _ _)

omit [Fintype ι] in
lemma ann_first (i : Fin s) : ann (Q.f i) (Q.form w) = w i • cre (Q.g i) vacuum := by
  rw [ann_form,sum_eq_single_of_mem i (mem_univ _)]
  · simp [Q.fg i i]
  · intro j _ hj
    simp [Q.hf.eq_iff,Ne.symm hj,Q.fg i j]

lemma form_coefficient (i : Fin s) :
    ‖innerC (Q.form w) (cre (Q.f i) (cre (Q.g i) vacuum))‖ = ‖w i‖ := by
  have z : cre (Q.g i) (0:State ι) = 0 := by funext s; simp [cre]
  have a : ann (Q.g i) (cre (Q.g i) (vacuum : State ι)) = vacuum := by
    have h := car_index (Q.g i) (Q.g i) (vacuum : State ι)
    rwa [vac_ann,z,add_zero,if_pos rfl] at h
  rw [← innerC_flip,Complex.norm_conj,innerC_cre,innerC_cre,ann_first,ann_scale,a,innerC_smul',
    innerC_self,vac_sq]
  simp

end Pairing

lemma view_tr_pos (U : Frame ι) (hp : p ≠ 0) (hq : q ≠ 0) {a b : State ι}
    (ha : Degree p a) (hb : Degree q b) : tr (U.view p a) (U.view q b) = tr a b := by
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq
  exact U.view_tr ha hb

/-- The product identity at an extremal triple forces the two-form to be stable. -/
theorem stable_of_product {b c : ℕ} (hb : 3 ≤ b) (hc : 2 ≤ c) (hbc : 6 ≤ b+c)
    (hd : Fintype.card ι = 2*(b+c+1)+2)
    (ho : Degree 2 ω) (ha : Degree (2*b+1) α) (hz : Degree (2*c) ζ)
    (no : Fock.sq ω = 1) (na : Fock.sq α = 1) (nz : Fock.sq ζ = 1)
    (eo : ann e ω = 0) (ea : ann e α = 0) (ez : ann e ζ = 0) {H : ℝ} (hH : 0 < H)
    (star : ∀ η, Degree 2 η →
      Fock.sq (wedge (wedge α ζ) (cre e η)) = H*‖innerC ω η‖^2) : Stable ω ζ b c H := by
  obtain ⟨V,hV,f,g,w,fi,gi,fg,fA,gA,he⟩ := Frame.pair_form (b+c+1) (standard ι) ho
    (univ.erase e) (by
      intro i hi
      have : i = e := by simpa using hi
      rw [this,standard_cut,eo])
    (by rw [card_erase_of_mem (mem_univ _),card_univ]; omega)
    (by rw [card_erase_of_mem (mem_univ _),card_univ]; omega)
  let Q : Pairing ι (b+c+1) := ⟨f,g,fi,gi,fg⟩
  have Ve : V.vec e = (standard ι).vec e := hV e (by simp)
  have cute (t : State ι) : V.cut e t = ann e t :=
    (Frame.cut_congr Ve t).trans (standard_cut e t)
  have cree (t : State ι) : create (V.vec e) t = cre e t := by
    rw [Ve]
    simp [standard,Frame.ofComplete,create,ite_smul]
  have v0 (q : ℕ) (t : State ι) (ht : Degree (q+1) t) (h0 : ann e t = 0) :
      ann e (V.view (q+1) t) = 0 := by
    rw [V.ann_view ht,cute,h0,V.view_zero]
  have vac0 : V.view 0 (vacuum : State ι) = vacuum := rfl
  have vpair (i j : ι) : V.view 2 (create (V.vec i) (create (V.vec j) vacuum)) =
      cre i (cre j vacuum) := by
    rw [V.view_create (p:=1) (create_deg vac_deg _),V.view_create (p:=0) vac_deg,vac0]
  have dpair (i j : ι) : Degree 2 (create (V.vec i) (create (V.vec j) (vacuum : State ι))) :=
    create_deg (create_deg vac_deg _) _
  have vo : V.view 2 ω = Q.form w := by
    rw [he,V.view_sum]
    simp only [V.view_scale,vpair]
    rfl
  let α' := V.view (2*b+1) α
  let ζ' := V.view (2*c) ζ
  have hα' : Degree (2*b+1) α' := V.view_deg ha
  have hζ' : Degree (2*c) ζ' := V.view_deg hz
  have vprod {η : State ι} (hη : Degree 2 η) :
      Fock.sq (wedge (wedge α' ζ') (cre e (V.view 2 η))) = H*‖innerC ω η‖^2 := by
    rw [← star η hη,← V.view_sq (wedge_deg (wedge_deg ha hz) (cre_deg hη e)),
      V.view_wedge (wedge_deg ha hz) (cre_deg hη e),V.view_wedge ha hz,← cree η,V.view_create hη]
  have dim : Fintype.card ι = (2*b+1)+2*c+3 := by omega
  have self : H = Fock.sq (wedge (wedge α' ζ') (cre e (Q.form w))) := by
    rw [← vo,vprod ho,innerC_self,no]; simp
  have S := Q.stable w (e:=e) (α:=α') (ζ:=ζ') rfl hb hc hbc (by omega)
    (fun i => (mem_erase.mp (fA i)).1) (fun i => (mem_erase.mp (gA i)).1) hα' hζ'
    ((V.view_sq ha).trans na) ((V.view_sq hz).trans nz)
    (v0 (2*b) α ha ea) (by
      obtain ⟨k,hk⟩ : ∃ k, 2*c = k+1 := ⟨2*c-1,by omega⟩
      unfold ζ'
      rw [hk] at hz ⊢
      exact v0 k ζ hz ez)
    (by rw [← Q.form_sq w,← vo,V.view_sq ho,no]) hH (by
      intro i
      have h := vprod (dpair (f i) (g i))
      have k : ‖innerC ω (create (V.vec (f i)) (create (V.vec (g i)) vacuum))‖ = ‖w i‖ := by
        rw [← V.view_innerC ho (dpair _ _),vo,vpair]
        exact Q.form_coefficient w i
      rw [k,vpair] at h
      rw [← h]
      exact joint dim hα' hζ' (Q.fg i i))
    (by
      have h := whole (e:=e) dim (Q.form_deg w) hα' hζ'
      rwa [← self,(V.view_sq hz).trans nz,mul_one] at h)
    (by
      have h := whole (e:=e) (p:=2*c) (q:=2*b+1) (by omega) (Q.form_deg w) hζ' hα'
      rwa [wedge_swap hζ' hα',wedge_singleL,sign_sq,← self,(V.view_sq ha).trans na,
        mul_one] at h)
  have t2 {q : ℕ} (hq : q ≠ 0) {t : State ι} (ht : Degree q t) :
      tr (V.view q t) (Q.form w) = tr t ω := by
    rw [← vo]; exact view_tr_pos V hq (by decide) ht ho
  obtain ⟨le,corr,W,W0,Wd,Wt,Wo,Wh⟩ := S
  refine ⟨le,?_,W,W0,Wd,?_,?_,?_⟩
  · rwa [t2 (by omega) hz] at corr
  · rw [← vo,view_tr_pos V (by decide) (by decide) ho ho] at Wt
    exact Wt
  · intro v hv nv
    have h := Wo (V.view 1 v) (V.view_deg hv) ((V.view_sq hv).trans nv)
    rwa [t2 (by decide) hv] at h
  · intro θ hθ nθ
    have h := Wh (V.view 3 θ) (V.view_deg hθ) ((V.view_sq hθ).trans nθ)
    rwa [t2 (by decide) hθ] at h

end
end B26.Color.ThreeSharp
