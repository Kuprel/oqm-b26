import B26.TwoHoles
import B26.SelfProduct

/-! Removing an arbitrary vacant complex orbital. The induced
restriction is isometric on both inputs and their exterior product. -/
namespace B26.Fock
open Finset
open scoped ComplexConjugate
noncomputable section
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

private lemma align (a : ℂ) : ∃ t : ℂ, ‖t‖ = 1 ∧ t*a = (‖a‖:ℂ) := by
  by_cases h : a = 0
  · exact ⟨1,norm_one,by simp [h]⟩
  exact ⟨(‖a‖:ℂ)/a,by simp [norm_ne_zero_iff.mpr h],div_mul_cancel₀ _ h⟩

lemma clear_orbital (e : ι → ℂ) (he : ∑ j, ‖e j‖^2 = 1) (i : ι) :
    ∃ u : ι → ℂ, ∀ x : State ι, annihilate e x = 0 → ann i (mirror u x) = 0 := by
  obtain ⟨t,ht,hi⟩ := align (e i)
  let u (j : ι) : ℂ := (if j = i then 1 else 0) + t*e j
  have hui : u i = 1 + (‖e i‖:ℂ) := by simp [u,hi]
  have hnorm : ∑ j, ‖u j‖^2 = 2*(1+‖e i‖) := by
    have h (j : ι) : ‖u j‖^2 = (if j = i then 1+2*‖e i‖ else 0) + ‖e j‖^2 := by
      by_cases hj : j = i
      · subst j
        rw [hui,if_pos rfl,← Complex.ofReal_one,← Complex.ofReal_add,Complex.norm_real,
          Real.norm_eq_abs,abs_of_nonneg (by positivity)]
        ring
      · simp [u,hj,ht]
    simp only [h,sum_add_distrib,he]
    simp; ring
  refine ⟨u,fun x hx => ?_⟩
  have a : annihilate u x = ann i x := by
    have aux (j : ι) : conj (u j) • ann j x =
        (if j = i then ann i x else 0) + conj t • (conj (e j) • ann j x) := by
      by_cases hj : j = i
      · subst j; simp [u,add_smul,mul_smul]
      · simp [u,hj,mul_smul]
    rw [annihilate]
    simp only [aux,sum_add_distrib,← smul_sum]
    rw [← annihilate,hx]; simp
  have b : ann i (ann i x) = 0 := by
    funext s; by_cases hs : i ∈ s <;> simp [ann,hs]
  have c : ann i (create u (ann i x)) = u i • ann i x := by
    have aux (j : ι) : ann i (cre j (ann i x)) = if i = j then ann i x else 0 := by
      have h := car_index i j (ann i x)
      rwa [b,show cre j (0:State ι) = 0 by funext s; simp [cre],add_zero] at h
    simp [create,ann_finsum,ann_scale,aux,smul_ite]
  have hcast : ((-2/(2*(1+‖e i‖)):ℝ):ℂ) * u i = -1 := by
    rw [hui]
    have hn : (1:ℂ)+‖e i‖ ≠ 0 := by exact_mod_cast (by positivity : (1:ℝ)+‖e i‖ ≠ 0)
    push_cast
    field_simp
  rw [mirror,hnorm,a,ann_add,← Complex.coe_smul,ann_scale,c,smul_smul,hcast,
    neg_one_smul,neg_add_cancel]

lemma absent_sq {x : State ι} {i : ι} (h : ann i x = 0) :
    sq (shrink ({i}:Finset ι)ᶜ x) = sq x := by
  apply shrink_full
  intro t ht
  obtain ⟨j,hj,hj'⟩ := not_subset.mp ht
  simp at hj'; subst j
  have e := occ i x t
  rw [h,if_pos hj] at e
  exact e.symm.trans (by simp [cre])

theorem vacant_bound {p q : ℕ} {B : ℝ}
    (h : ∀ i : ι, Bound ↥(({i}:Finset ι)ᶜ) (p+1) (q+1) B)
    {e : ι → ℂ} (he : ∑ i, ‖e i‖^2 = 1) {x y : State ι}
    (hx : Degree (p+1) x) (hy : Degree (q+1) y)
    (ax : annihilate e x = 0) (ay : annihilate e y = 0) :
    sq (wedge x y) ≤ B * sq x * sq y := by
  obtain ⟨i,_⟩ := exists_ne_zero_of_sum_ne_zero (he.trans_ne one_ne_zero)
  obtain ⟨u,hu⟩ := clear_orbital e he i
  have hxy : annihilate e (wedge x y) = 0 := by
    rw [annihilate_wedge hx,ax,ay]; funext t; simp [wedge]
  have g := h i _ _ (shrink_deg (mirror_deg hx u) _) (shrink_deg (mirror_deg hy u) _)
  rw [← shrink_product,mirror_wedge hx,absent_sq (hu _ hxy),absent_sq (hu x ax),
    absent_sq (hu y ay),mirror_sq,mirror_sq,mirror_sq] at g
  exact g

end
end B26.Fock

/-! First variations at a maximizer, retaining the occupied component
of the first input and the vacant component of the second. -/
namespace B26.Fock
open Finset
noncomputable section
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

lemma create_l (e : ι → ℂ) (x y : State ι) :
    wedge (create e x) y = create e (wedge x y) := by
  simp only [create,wedge_lsum,wedge_cl,cre_wedge_l]

lemma create_double_zero {p : ℕ} {x : State ι} (hx : Degree p x)
    (e : ι → ℂ) (y : State ι) : wedge (create e x) (create e y) = 0 := by
  rw [create_l]
  have h : wedge x (create e y) = ((-1:ℝ)^p) • create e (wedge x y) := by
    simp only [create,wedge_rsum,wedge_cr,cre_wedge_r hx,smul_sum]
    exact sum_congr rfl fun i _ => smul_comm _ _ _
  have a (r : ℂ) (v : State ι) : create e (r • v) = r • create e v := by
    simp only [create,cre_scale,smul_sum]
    exact sum_congr rfl fun i _ => smul_comm _ _ _
  rw [h,← Complex.coe_smul,a,create_twice,smul_zero]

lemma annihilate_deg {p : ℕ} {x : State ι} (hx : Degree (p+1) x)
    (e : ι → ℂ) : Degree p (annihilate e x) := by
  intro s hs
  rw [annihilate,Finset.sum_apply]
  exact sum_eq_zero fun i _ => by rw [Pi.smul_apply,ann_deg hx i s hs,smul_zero]

lemma twice_ann (e : ι → ℂ) (x : State ι) : annihilate e (annihilate e x) = 0 := by
  have h := ann_anti_c e e x
  rw [neg_one_smul,← add_eq_zero_iff_eq_neg] at h
  funext s; exact add_self_eq_zero.mp (congrFun h s)

def vacant (e : ι → ℂ) (x : State ι) :=
  (-1:ℝ) • create e (annihilate e x) + x

lemma vacant_deg {p : ℕ} {x : State ι} (hx : Degree (p+1) x) (e : ι → ℂ) :
    Degree (p+1) (vacant e x) := by
  intro s hs
  simp only [vacant,Pi.add_apply,Pi.smul_apply,occ_degree hx e s hs,hx s hs,
    smul_zero,add_zero]

lemma ann_vacant {e : ι → ℂ} (he : ∑ i, ‖e i‖^2 = 1) (x : State ι) :
    annihilate e (vacant e x) = 0 := by
  have h := car_c e (annihilate e x)
  rw [twice_ann,show create e (0:State ι) = 0 by simp [create,show ∀ i : ι,
    cre i (0:State ι) = 0 by intro i; funext s; simp [cre]],add_zero,he,one_smul] at h
  have l (a : ℂ) (y z : State ι) : annihilate e (a • y + z) =
      a • annihilate e y + annihilate e z := by
    simp only [annihilate,ann_add,ann_scale,smul_add,sum_add_distrib,smul_sum]
    congr 1
    exact sum_congr rfl fun i _ => smul_comm _ _ _
  rw [vacant,← Complex.coe_smul,l,h,Complex.coe_smul,neg_one_smul,neg_add_cancel]

lemma vacant_wedge {p : ℕ} {x : State ι} (hx : Degree (p+1) x) (e : ι → ℂ) (y : State ι) :
    wedge (vacant e x) (vacant e y) = vacant e (wedge x y) := by
  simp only [vacant,wedge_al,wedge_ar,wedge_singleL,wedge_singleR,
    create_double_zero (annihilate_deg hx e),smul_zero,zero_add,occupied_product hx,
    smul_add,add_assoc]
  rw [add_left_comm]

lemma best_trace {p q : ℕ} {x y : State ι} (hx : Degree (p+1) x)
    (hy : Degree (q+1) y) (sx : sq x = 1) (sy : sq y = 1)
    (hm : Bound ι (p+1) (q+1) (sq (wedge x y))) (e : ι → ℂ) :
    sq (annihilate e (wedge x y)) =
      sq (wedge x y) * (sq (annihilate e x) + sq (annihilate e y)) := by
  change ip (annihilate e (wedge x y)) (annihilate e (wedge x y)) = _
  rw [← adj_c,occupied_product hx,ip_add,best_left hx hy sx sy hm (occ_degree hx e),
    best_right hx hy sx sy hm (occ_degree hy e),adj_c,adj_c,mul_add]
  rfl

theorem best_delete {p q : ℕ} {x y : State ι} (hx : Degree (p+1) x)
    (hy : Degree (q+1) y) (sx : sq x = 1) (sy : sq y = 1)
    (hm : Bound ι (p+1) (q+1) (sq (wedge x y))) {B : ℝ}
    (hprev : ∀ i : ι, Bound ↥(({i}:Finset ι)ᶜ) (p+1) (q+1) B)
    (e : ι → ℂ) (he : ∑ i, ‖e i‖^2 = 1) :
    let a := sq (annihilate e x)
    let b := sq (annihilate e y)
    sq (wedge x y)*(1-a-b) ≤ B*((1-a-b)+a*b) := by
  dsimp only
  have h := vacant_bound hprev he (vacant_deg hx e) (vacant_deg hy e)
    (ann_vacant he x) (ann_vacant he y)
  rw [vacant_wedge hx] at h
  unfold vacant at h
  rw [empty_component e he,empty_component e he,empty_component e he,sx,sy,
    best_trace hx hy sx sy hm] at h
  linear_combination h

theorem best_split {p q : ℕ} {x y : State ι} (hx : Degree (p+1) x)
    (hy : Degree (q+1) y) (sx : sq x = 1) (sy : sq y = 1)
    (hpos : 0 < sq (wedge x y)) (hm : Bound ι (p+1) (q+1) (sq (wedge x y)))
    {B : ℝ} (hb : 0 ≤ B) (e : ι → ℂ) (he : ∑ i, ‖e i‖^2 = 1)
    (hprev : ∀ u v : State ι, Degree p u → Degree (q+1) v →
      annihilate e u = 0 → annihilate e v = 0 → sq (wedge u v) ≤ B * sq u * sq v) :
    let a := sq (annihilate e x)
    let b := sq (annihilate e y)
    sq (wedge x y)*a ≤ B*(a+b)*(1-b) := by
  dsimp only
  let z := wedge x y
  let v := vacant e y
  have hv := vacant_deg hy e
  have hv2 : sq v = 1 - sq (annihilate e y) := by
    unfold v vacant
    rw [empty_component e he y,sy]
  have hd := annihilate_deg hx e
  have hz := best_trace hx hy sx sy hm e
  have h := ip_sq (wedge (annihilate e x) v) (annihilate e z)
  have ha := hprev _ _ hd hv (twice_ann e x) (ann_vacant he y)
  rw [← adj_c,← create_l] at h
  have hcut : wedge (create e (annihilate e x)) v =
      wedge (create e (annihilate e x)) y := by
    unfold v vacant
    rw [wedge_ar,wedge_singleR,create_double_zero hd,smul_zero,zero_add]
  unfold z at h
  rw [hcut,hz] at h
  rw [best_left hx hy sx sy hm (occ_degree hx e),adj_c] at h
  rw [hv2] at ha
  rcases (sq_nn (annihilate e x)).eq_or_lt with hx0|hx0
  · rw [← hx0,mul_zero]
    exact mul_nonneg (mul_nonneg hb (add_nonneg le_rfl (sq_nn _))) (hv2 ▸ sq_nn v)
  apply le_of_mul_le_mul_left _ (mul_pos hpos hx0)
  rw [← pow_two]
  refine h.trans ?_
  exact (mul_le_mul_of_nonneg_right ha (mul_nonneg hpos.le
    (add_nonneg hx0.le (sq_nn _)))).trans_eq (by ring)

lemma pair_predecessor {m n : ℕ} (hd : Fintype.card ι = 2*m)
    (hn : n ≤ m) (hn' : 2 ≤ n) :
    Bound ι 2 (2*n-3) (catalogue m n 3) := by
  rw [← yang_catalogue hn (by omega),
    show 2*n-3=2*(n-2)+1 by omega,show (2*(n-2)+1)/2 = n-2 by omega]
  exact pair_odd (by omega)

/-- The occupied-orbital comparison at the outstanding cut in dimension
twelve. The two-form estimate has no pairing hypothesis on y. -/
theorem eight_split (hd : Fintype.card ι = 12) {x y : State ι}
    (hx : Degree 3 x) (hy : Degree 5 y) (sx : sq x = 1) (sy : sq y = 1)
    (hpos : 0 < sq (wedge x y)) (hm : Bound ι 3 5 (sq (wedge x y)))
    (e : ι → ℂ) (he : ∑ i, ‖e i‖^2 = 1) :
    let p := sq (annihilate e x)
    let q := sq (annihilate e y)
    sq (wedge x y)*p ≤ (9/5)*(p+q*(1-p-q)) := by
  dsimp only
  have h := pair_predecessor (m:=6) (n:=4) hd (by decide) (by decide)
  rw [show catalogue 6 4 3 = 9/5 by norm_num [catalogue]] at h
  exact (best_split hx hy sx sy hpos hm (by norm_num : (0:ℝ) ≤ 9/5) e he
    (fun u v hu hv _ _ => h u v hu hv)).trans_eq
    (by ring)

/-- At the three-particle cut, a fully occupied orbital in the test
vector suffices for the sharp bound in every even dimension. -/
theorem occupied_three {m n : ℕ} (hd : Fintype.card ι = 2*m)
    (hn : n ≤ m) (hn' : 2 ≤ n) {x z : State ι} (hx : Degree 3 x) (hz : Degree (2*n) z)
    (e : ι → ℂ) (he : ∑ i, ‖e i‖^2 = 1) (ho : sq (annihilate e x) = sq x) :
    rayleigh x z ≤ catalogue m n 3 * sq x * sq z := by
  have h0 := empty_component e he x
  rw [ho,sub_self,sq_zero_iff,neg_one_smul,neg_add_eq_zero] at h0
  have hz' : Degree (3+(2*n-3)) z := by rw [show 3+(2*n-3)=2*n by omega]; exact hz
  have hc : 0 ≤ catalogue m n 3 := by
    rw [← yang_catalogue hn (by omega)]; exact (yang_pos ..).le
  have h := pair_predecessor hd hn hn' _ _ (annihilate_deg hx e) (residual_degree hx hz')
  rw [ho] at h
  have a := create_bound e (wedge (annihilate e x) (residual x z))
  rw [he,one_mul,← create_l,h0] at a
  have b := ip_sq (wedge x (residual x z)) z
  rw [residual_pairing] at b
  unfold rayleigh
  rcases (sq_nn (residual x z)).eq_or_lt with h1 | h1
  · rw [← h1]; exact mul_nonneg (mul_nonneg hc (sq_nn _)) (sq_nn _)
  apply le_of_mul_le_mul_right _ h1
  rw [← pow_two]
  exact b.trans ((mul_le_mul_of_nonneg_right (a.trans h) (sq_nn z)).trans_eq (by ring))

/-- In eleven orbitals the factors remaining after the split live
in ten. The odd two-form bound there is 3/2. -/
theorem eleven_split (hd : Fintype.card ι = 11) {x y : State ι}
    (hx : Degree 3 x) (hy : Degree 3 y) (sx : sq x = 1) (sy : sq y = 1)
    (hpos : 0 < sq (wedge x y)) (hm : Bound ι 3 3 (sq (wedge x y)))
    (e : ι → ℂ) (he : ∑ i, ‖e i‖^2 = 1) :
    let p := sq (annihilate e x)
    let q := sq (annihilate e y)
    sq (wedge x y)*p ≤ (3/2)*(p+q*(1-p-q)) := by
  have hprev (i : ι) : Bound ↥(({i}:Finset ι)ᶜ) 2 3 (3/2) := by
    have h := pair_predecessor (ι:=↥(({i}:Finset ι)ᶜ)) (m:=5) (n:=3)
      (by rw [Fintype.card_coe,card_compl,card_singleton,hd]) (by decide) (by decide)
    rw [show catalogue 5 3 3 = 3/2 by norm_num [catalogue]] at h
    exact h
  dsimp only
  exact (best_split hx hy sx sy hpos hm (by norm_num : (0:ℝ) ≤ 3/2) e he
    (fun _ _ hu hv au av => vacant_bound hprev he hu hv au av)).trans_eq (by ring)

end
end B26.Fock

/-! Exact scalar certificate for the estimate in EIGHT.md.
The one-orbital comparisons and the pair-matrix inequality are hypotheses
of this result. It is not an unconditional eight-particle theorem. -/
namespace B26.Eight
open Finset
noncomputable section
variable {ι : Type*} [Fintype ι]

/-- Occupations of the three-form and four-form, with the five-form
occupation equal to the remaining part. -/
structure Marginal (F p c : ℝ) : Prop where
  hp : 0 ≤ p
  hc : 0 ≤ c
  hq : 0 ≤ 1-p-c
  erase : F*c ≤ (751/500) * (c+p*(1-p-c))
  split : F*p ≤ (9/5) * (p+c*(1-p-c))

lemma ranges {F p c : ℝ} (hf : 37/20 ≤ F) (h : Marginal F p c) :
    p ≤ 18/25 ∧ c ≤ 2/5 ∧ (p+23/100)*c ≤ p*(1-p) := by
  have he : 23/100*c ≤ p*(1-p-c) := by
    linarith only [h.erase,h.hc,mul_le_mul_of_nonneg_right hf h.hc]
  have hs : 1/36*p ≤ c*(1-p-c) := by
    linarith only [h.split,mul_le_mul_of_nonneg_right hf h.hp]
  refine ⟨?_,?_,by linarith only [he]⟩
  · by_contra! hbad
    have e : 0 ≤ 1-p := by linarith [h.hc,h.hq]
    nlinarith only [hs,sq_nonneg (c-(1-p-c)),hbad,
      mul_nonneg (sub_nonneg.mpr hbad.le) e]
  · by_contra! hbad
    have e : 0 ≤ 1-c := by linarith [h.hp,h.hq]
    nlinarith only [he,sq_nonneg (p-(1-p-c)),hbad,
      mul_nonneg (sub_nonneg.mpr hbad.le) e]

lemma plane {F p c : ℝ} (hf : 37/20 ≤ F) (h : Marginal F p c) :
    867/500*p^2 - 34/25*p*c ≤
      1547/5750 + 6211477/6365250*p - 67318453/50922000*c := by
  obtain ⟨hp,_,he⟩ := ranges hf h
  have hm : 0 ≤ 67318453/50922000-34/25*p := by linarith
  apply le_of_mul_le_mul_left _ (show 0 < p+23/100 by linarith [h.hp])
  have g := mul_le_mul_of_nonneg_left he hm
  have k := mul_nonneg (sub_nonneg.mpr hp) (sq_nonneg (p-1/6))
  linear_combination g + (1547/500)*k

theorem score (hd : Fintype.card ι = 12) {F : ℝ} (hf : 37/20 ≤ F) (p c : ι → ℝ)
    (hp : ∑ i, p i = 3) (hc : ∑ i, c i = 4) (h : ∀ i, Marginal F (p i) (c i)) :
    867/500*(∑ i, p i ^ 2) - 34/25*(∑ i, p i * c i) ≤ 2210221/2546100 := by
  have e := sum_le_sum (s:=univ) (fun i _ => plane hf (h i))
  simp only [mul_assoc,sum_sub_distrib,sum_add_distrib,← mul_sum,hp,hc,sum_const,
    card_univ,hd,nsmul_eq_mul] at e
  linarith only [e]

open B26.Fock
variable [LinearOrder ι]

/-- The two sets of marginals are taken in eigenbases of A and C.
Here hpair is the result of the pair-matrix contraction with a = 17/10.
The proof uses the self-product estimate in the second basis. -/
theorem upper_of_marginals (hd : Fintype.card ι = 12) {F : ℝ}
    (hF : Bound ι 3 4 F) {z : State ι} (hz : Degree 4 z) (sz : Fock.sq z = 1)
    (U : Frame ι) (p c p' : ι → ℝ)
    (hp : ∑ i, p i = 3) (hc : ∑ i, c i = 4)
    (h : ∀ i, Marginal F (p i) (c i))
    (h' : ∀ i, Marginal F (p' i) (Fock.sq (U.cut i z)))
    (hpair : 17/5*(F-1) ≤ Fock.sq (wedge z z) - 2 +
      11/10*(∑ i, Fock.sq (U.cut i z)^2) + 867/500*(∑ i, p i ^ 2) -
      34/25*(∑ i, p i * c i) + 81/5500) :
    F < 37/20 := by
  by_contra! hf
  have hs := score hd hf p c hp hc h
  have hh := square_purity hz sz U hF
  have he : ∑ i, Fock.sq (U.cut i z)^2 ≤ 2/5*4 := by
    have e := sum_le_sum (s:=univ) (fun i _ => mul_le_mul_of_nonneg_right
      (ranges hf (h' i)).2.1 (sq_nn (U.cut i z)))
    simp only [← pow_two,← mul_sum,U.trace_sq hz,sz,mul_one] at e
    exact_mod_cast e
  have hnn : 0 ≤ ∑ i, Fock.sq (U.cut i z)^2 := sum_nonneg (fun _ _ => sq_nonneg _)
  linarith only [hh,hpair,hs,he,hf,mul_le_mul_of_nonneg_right hf hnn]

end
end B26.Eight

/-! Retaining the sum of squared occupations in eleven orbitals. -/
namespace B26.Eight
noncomputable section
open Finset

private lemma quartic {v : ℝ} (hv : 1/750 ≤ v) (hv' : v ≤ 3/20) :
    (3*(1-v)-64/25)*(1-v)*(v-1/750)^2 ≤
      (1-v-17/40)^2*(v+1/750)^2 := by
  have hq : 0 ≤ 860957/450000000 - 1094567/9000000*v + 3001/1500*v^2 := by
    have e := sq_nonneg (v - (1094567/9000000)/(2*(3001/1500)))
    linarith only [e]
  have h0 : 0 ≤ v := by linarith
  have h1 := mul_nonneg h0 hq
  have h2 := mul_nonneg (pow_nonneg h0 3) (sub_nonneg.mpr hv')
  linear_combination h1 + 2*h2 + (7/48000)*hv

lemma weighted_term {r z : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (hz : 0 ≤ z)
    (h : (1-r+1/750)*z ≤ 1-r-1/750) :
    3*r^2*z^2 - r^2 ≤ 64/25*(r*z^2) - 17/20*r + (17/40)^2 := by
  suffices e : (3*r-64/25)*r*z^2 ≤ (r-17/40)^2 by linarith only [e]
  rcases le_or_gt (3*r) (64/25) with ht | ht
  · exact (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hr) (sq_nonneg z)).trans
      (sq_nonneg _)
  have hp : 0 < 1-r+1/750 := by linarith
  have hs := pow_le_pow_left₀ (mul_nonneg hp.le hz) h 2
  have he := quartic (v:=1-r) (by linarith [mul_nonneg hp.le hz]) (by linarith)
  rw [sub_sub_cancel] at he
  apply le_of_mul_le_mul_right _ (pow_pos hp 2)
  refine le_trans ?_ he
  exact le_trans (le_of_eq (by ring : (3*r-64/25)*r*z^2*(1-r+1/750)^2 =
    (3*r-64/25)*r*((1-r+1/750)*z)^2))
    (mul_le_mul_of_nonneg_left hs (mul_nonneg (sub_nonneg.mpr ht.le) hr))

/-- The 33 outcomes come from the three difference-matrix eigenbases.
The last hypothesis uses the Hilbert–Schmidt identity for the three
axes, with the total purity bounded below by its diagonal part. -/
theorem eleven_score {α : Type*} [Fintype α] (hd : Fintype.card α = 33)
    {H : ℝ} (r z : α → ℝ) (hr : ∀ i, 0 ≤ r i) (hr' : ∀ i, r i ≤ 1)
    (hz : ∀ i, 0 ≤ z i) (ht : ∑ i, r i = 18)
    (hw : ∑ i, r i * z i ^ 2 ≤ 6)
    (hl : 751/500 ≤ H → ∀ i, (1-r i+1/750)*z i ≤ 1-r i-1/750)
    (hs : 12*(H-1) ≤ 3*(∑ i, r i ^ 2 * z i ^ 2) - ∑ i, r i ^ 2) :
    H < 751/500 := by
  by_contra! he
  have hh := sum_le_sum (s:=univ) (fun i _ => weighted_term (hr i) (hr' i) (hz i) (hl he i))
  simp only [mul_assoc,sum_sub_distrib,sum_add_distrib,← mul_sum,ht,sum_const,card_univ,hd,
    nsmul_eq_mul] at hh
  linarith only [he,hh,hw,hs]

end
end B26.Eight

namespace B26.Fock
open Finset
noncomputable section
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- Assuming the eleven-orbital three-form estimate, both orbital
comparisons in Eight.Marginal follow from stationarity. -/
theorem eight_marginal (hd : Fintype.card ι = 12) {x y : State ι}
    (hx : Degree 3 x) (hy : Degree 5 y) (sx : sq x = 1) (sy : sq y = 1)
    (hpos : 0 < sq (wedge x y)) (hm : Bound ι 3 5 (sq (wedge x y)))
    (h11 : ∀ i : ι, Bound ↥(({i}:Finset ι)ᶜ) 3 3 (751/500))
    (e : ι → ℂ) (he : ∑ i, ‖e i‖^2 = 1) :
    let p := sq (annihilate e x)
    let q := sq (annihilate e y)
    Eight.Marginal (sq (wedge x y)) p (1-p-q) := by
  have hprev (i : ι) : Bound ↥(({i}:Finset ι)ᶜ) 3 5 (751/500) :=
    ((h11 i).cycle (p:=5) (by rw [Fintype.card_coe,card_compl,card_singleton,hd])
      (by norm_num)).swap
  have h1 := best_delete hx hy sx sy hm hprev e he
  have h2 := eight_split hd hx hy sx sy hpos hm e he
  have h3 := best_occupation hx hy sx sy hpos hm e
  rw [he] at h3
  dsimp only at h1 h2 ⊢
  refine ⟨sq_nn _,by linarith only [h3],?_,?_,?_⟩
  · linarith only [sq_nn (annihilate e y)]
  · linear_combination h1
  · linear_combination h2

/-- The pointwise constraint for eleven_score. Either direction of
the three-form pair may have the larger occupation. -/
theorem eleven_direction (hd : Fintype.card ι = 11) {x y : State ι}
    (hx : Degree 3 x) (hy : Degree 3 y) (sx : sq x = 1) (sy : sq y = 1)
    (hm : Bound ι 3 3 (sq (wedge x y))) (hH : 751/500 ≤ sq (wedge x y))
    (e : ι → ℂ) (he : ∑ i, ‖e i‖^2 = 1) :
    let p := sq (annihilate e x)
    let q := sq (annihilate e y)
    (1-(p+q)+1/750)*(|p-q|/(p+q)) ≤ 1-(p+q)-1/750 := by
  have hpos : 0 < sq (wedge x y) := by linarith
  have h1 := eleven_split hd hx hy sx sy hpos hm e he
  have hrev : sq (wedge y x) = sq (wedge x y) := by
    rw [wedge_swap hy hx,sq_scale]; norm_num
  have h2 := eleven_split hd hy hx sy sx (hrev.symm ▸ hpos) (by rw [hrev]; exact hm) e he
  rw [hrev] at h2
  dsimp only at h1 h2 ⊢
  have hp := sq_nn (annihilate e x)
  have hq := sq_nn (annihilate e y)
  rcases (add_nonneg hp hq).eq_or_lt with h0|h0
  · rw [← h0]; norm_num
  rw [← mul_div_assoc,div_le_iff₀ h0]
  rcases le_total (sq (annihilate e x)) (sq (annihilate e y)) with hle|hle
  · rw [abs_of_nonpos (sub_nonpos.mpr hle)]
    linarith only [h2,mul_le_mul_of_nonneg_right hH hq]
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    linarith only [h1,mul_le_mul_of_nonneg_right hH hp]

end
end B26.Fock
