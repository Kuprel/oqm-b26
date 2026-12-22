import B26.NoThree

/-!
Relative bounds for creation and annihilation by an arbitrary two-form.
In an odd determinant at least one pair must be split. Removing this
zero contribution improves the Cauchy bound by one orbital. The change
of frame preserves the wedge norm and does not decrease the contraction
norm, so the estimate returns to the original complex coordinates.
-/

namespace B26.Color.PairEnergy
open Finset B26.Fock
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι]

lemma mirror_add (e : ι → ℂ) (x y : State ι) :
    mirror e (x+y) = mirror e x + mirror e y := by
  simp only [mirror,create,annihilate,ann_add,cre_add,smul_add,sum_add_distrib]
  abel

lemma mirror_ip (e : ι → ℂ) (x y : State ι) :
    ip (mirror e x) (mirror e y) = ip x y := by
  have h := mirror_sq e (x+y)
  rw [mirror_add] at h
  have expand (u v : State ι) :
      Fock.sq (u+v) = Fock.sq u + 2*ip u v + Fock.sq v := by
    simpa only [one_smul,one_pow,mul_one] using sq_expand 1 u v
  rw [expand,expand x,mirror_sq,mirror_sq] at h
  linarith only [h]

lemma mirror_cut_ge {x : State ι} (hx : Degree 2 x) (e : ι → ℂ) (y : State ι) :
    Fock.sq (rightCut x y) ≤ Fock.sq (rightCut (mirror e x) (mirror e y)) := by
  let w := rightCut x y
  have hs := ip_sq (mirror e w) (rightCut (mirror e x) (mirror e y))
  rw [cut_adjoint, mirror_wedge hx, mirror_ip, ← cut_adjoint, mirror_sq] at hs
  rcases (sq_nn w).eq_or_lt with h|h
  · exact h.ge.trans (sq_nn _)
  apply le_of_mul_le_mul_left _ h
  change (Fock.sq w)^2 ≤ _ at hs
  rw [pow_two] at hs
  exact hs

lemma cont_cut :
    Continuous (fun w : State ι × State ι => Fock.sq (rightCut w.1 w.2)) := by
  apply continuous_sq.comp (f:=fun w : State ι × State ι => rightCut w.1 w.2)
  apply continuous_pi
  intro b
  unfold rightCut
  refine continuous_finsetSum _ fun a _ => ?_
  unfold cut
  by_cases h : Disjoint a b <;> simp only [h,if_true,if_false] <;> fun_prop

end
end B26.Color.PairEnergy

namespace B26.Color.PairEnergy
open Finset B26.Fock
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι]

lemma lock_both {q : ℕ} {x y : State ι} (hx : Degree 2 x) (hy : Degree (q+1) y)
    (sx : Fock.sq x = 1) (sy : Fock.sq y = 1) {s : Finset ι} (hs : separated x s)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) :
    ∃ u v : State ι, Degree 2 u ∧ Degree (q+1) v ∧ Fock.sq u = 1 ∧ Fock.sq v = 1 ∧
      Fock.sq (wedge u v) = Fock.sq (wedge x y) ∧ Fock.sq (rightCut x y) ≤ Fock.sq (rightCut u v) ∧ (∀ l ∉ s, ann l u = ann l x) ∧
      isolated u i j ∧ isolated u j i := by
  let C := (unitForms ι 2 ×ˢ unitForms ι (q+1)) ∩
    {w : State ι × State ι | Fock.sq (wedge w.1 w.2) = Fock.sq (wedge x y)} ∩
    {w : State ι × State ι | Fock.sq (rightCut x y) ≤ Fock.sq (rightCut w.1 w.2)} ∩
    {w : State ι × State ι | ∀ l ∉ s, ann l w.1 = ann l x}
  have hc : IsCompact C := by
    apply IsCompact.inter_right
    · apply IsCompact.inter_right _ (isClosed_le continuous_const cont_cut)
      apply IsCompact.inter_right ((compact_forms (ι:=ι) 2).prod (compact_forms (q+1)))
      exact isClosed_eq (continuous_sq.comp continuous_product) continuous_const
    simp only [Set.ofPred_forall]
    apply isClosed_iInter; intro l
    apply isClosed_iInter; intro _
    exact isClosed_eq (continuous_pi (row_continuous l)) continuous_const
  obtain ⟨⟨u,v⟩,hw,hm⟩ := hc.exists_isMaxOn
    (show C.Nonempty from ⟨(x,y),⟨⟨⟨⟨hx,sx⟩,⟨hy,sy⟩⟩,rfl⟩,(le_refl (Fock.sq (rightCut x y)))⟩,fun _ _ => rfl⟩)
    (row_continuous i {j}).norm.continuousOn
  obtain ⟨⟨⟨⟨⟨hu,su⟩,⟨hv,sv⟩⟩,hval⟩,hge⟩,hfix⟩ := hw
  change Degree 2 u at hu
  change Degree (q+1) v at hv
  have hsep : separated u s := by
    intro l hl a ha
    rw [show ann l u = ann l x from hfix l hl,hs l hl a ha]
  have best (a : ι) (ha : a ∈ s) (k : ι) (hk : k ∈ s) (t : ℂ) :
      ‖ann i (mirror (planeVec a k t) u) {j}‖ ≤ ‖ann i u {j}‖ := by
    let e := planeVec a k t
    apply (isMaxOn_iff.mp hm (mirror e u,mirror e v))
    refine ⟨⟨⟨⟨⟨mirror_deg hu e,(mirror_sq e u).trans su⟩,
      ⟨mirror_deg hv e,(mirror_sq e v).trans sv⟩⟩,?_⟩,hge.trans (mirror_cut_ge hu e v)⟩,?_⟩
    · change Fock.sq (wedge (mirror e u) (mirror e v)) = _
      rw [mirror_wedge hu,mirror_sq]; exact hval
    · intro l hl
      have hla : l ≠ a := fun h => hl (h.symm ▸ ha)
      have hlk : l ≠ k := fun h => hl (h.symm ▸ hk)
      change ann l (mirror e u) = _
      rw [ann_mirror (by simp [e,planeVec,hla,hlk] : e l = 0),
        mirror_fix t (ann_deg hu l) (hsep l hl a ha) (hsep l hl k hk)]
      exact hfix l hl
  refine ⟨u,v,hu,hv,su,sv,hval,hge,hfix,isolate_row hsep hi hij
    (fun k hk _ _ t => best j hj k hk t),isolate_row hsep hj hij.symm ?_⟩
  intro k hk _ _ t
  rw [row_swap _ j i,row_swap u j i,norm_neg,norm_neg]
  exact best i hi k hk t

theorem paired_comparison {q : ℕ} {x y : State ι} (hx : Degree 2 x)
    (hy : Degree (q+1) y) (sx : Fock.sq x = 1) (sy : Fock.sq y = 1)
    {s : Finset ι} (hs : separated x s) {n : ℕ} (hn : s.card = 2*n) :
    ∃ u v : State ι, Degree 2 u ∧ Degree (q+1) v ∧ Fock.sq u = 1 ∧ Fock.sq v = 1 ∧
      Fock.sq (wedge u v) = Fock.sq (wedge x y) ∧ Fock.sq (rightCut x y) ≤ Fock.sq (rightCut u v) ∧ (∀ l ∉ s, ann l u = ann l x) ∧ pairedOn u s := by
  induction n generalizing x y s with
  | zero =>
    refine ⟨x,y,hx,hy,sx,sy,rfl,le_rfl,fun _ _ => rfl,?_⟩
    intro t ht ho
    have := card_le_card ht
    omega
  | succ n ih =>
    obtain ⟨i,j,t,hij,hi,hj,ht,rfl⟩ := separate (n:=n) (by omega : s.card = 2*n+2)
    obtain ⟨u,v,hu,hv,su,sv,he,hr,hf,ai,aj⟩ :=
      lock_both hx hy sx sy hs (show i ∈ insert i (insert j t) by simp) (by simp) hij
    have sep : separated u t := by
      intro l hl k hk
      by_cases li : l = i
      · subst l; exact ai k (by rintro rfl; contradiction)
      by_cases lj : l = j
      · subst l; exact aj k (by rintro rfl; contradiction)
      have hlt : l ∉ insert i (insert j t) := by simp [li,lj,hl]
      rw [hf l hlt,hs l hlt k (by simp [hk])]
    obtain ⟨u',v',hu',hv',su',sv',he',hr',hf',hp⟩ := ih hu hv su sv sep ht
    refine ⟨u',v',hu',hv',su',sv',he'.trans he,hr.trans hr',?_,pairedOn_add hij hi hj ?_ ?_ hp⟩
    · intro l hl
      exact (hf' l (fun e => hl (by simp [e]))).trans (hf l hl)
    · intro k hk; rw [hf' i hi,ai k hk]
    · intro k hk; rw [hf' j hj,aj k hk]

end
end B26.Color.PairEnergy

namespace B26.Color.PairEnergy
open Finset B26.Fock
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι] {x y : State ι} {p : ℕ}

lemma row_bound (hx : Degree 2 x) (hy : Degree p y)
    (ho : p % 2 = 1) (hp : pairedOn x univ) (s : Finset ι) :
    ‖(2:ℝ) • wedge x y s‖ ^ 2 ≤
      ((p:ℝ)+1) * ∑ i, ‖cre i (wedge (ann i x) y) s‖^2 := by
  by_cases hs : s.card = 2+p
  · obtain ⟨i,hi,j,_,hj,a,_⟩ := hp s (subset_univ _) (by omega)
    let f (k : ι) := cre k (wedge (ann k x) y) s
    have z : f i = 0 := by
      rw [show f i = cre i (wedge (ann i x) y) s from rfl,← cre_wedge_l,wedge]
      apply sum_eq_zero
      intro u hu
      simp only [Fock.occ]
      by_cases h : i ∈ u
      · have h0 : x u = 0 := by
          by_contra hn
          exact hj (mem_powerset.mp hu (isolated_mem hx a hn h))
        simp [h,h0]
      · simp [h]
    have e : (2:ℝ) • wedge x y s = ∑ k ∈ s.erase i, f k := by
      have h := congrArg (fun u => wedge u y s) (number hx)
      simp only [wedge_lsum,Finset.sum_apply,wedge_singleL,Pi.smul_apply,cre_wedge_l,
        Nat.cast_ofNat] at h
      rw [← h]
      change ∑ k, f k = _
      symm
      refine sum_subset (subset_univ _) ?_
      intro k _ hn
      by_cases he : k = i
      · exact he ▸ z
      · have h0 : k ∉ s := fun t => hn (mem_erase.mpr ⟨he,t⟩)
        simp [f,cre,h0]
    rw [e]
    have h := B26.sum_bound (s.erase i) f (fun _ => 1) (fun k => ‖f k‖^2)
      (L:=1) zero_le_one (by intros; exact zero_le_one)
      (fun _ _ => sq_nonneg _) (fun _ _ => by simp)
    simp only [sum_const,card_erase_of_mem hi,hs,nsmul_eq_mul,mul_one,one_mul,
      show 2+p-1=p+1 by omega,Nat.cast_add,Nat.cast_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
      (subset_univ _) (fun _ _ _ => sq_nonneg _)) (by positivity))
  · rw [wedge_deg hx hy s hs,smul_zero,norm_zero,zero_pow (by decide : 2 ≠ 0)]
    positivity

end
end B26.Color.PairEnergy

namespace B26.Color.PairEnergy
open Finset B26.Fock
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι] {x y : State ι} {p : ℕ}

lemma insert_le (i : ι) (x : State ι) : Fock.sq (cre i x) ≤ Fock.sq x := by
  have hc := congrArg (fun s => ip s x) (car_index i i x)
  simp only [if_true,ip_add,adjoint] at hc
  rw [ip_comm (ann i (cre i x)),← adjoint] at hc
  exact (le_add_of_nonneg_right (sq_nn (ann i x))).trans hc.le

lemma one_order {u : State ι} (hu : Degree 1 u) (v : State ι) :
    Fock.sq (wedge u v) = Fock.sq u * Fock.sq v - Fock.sq (rightCut u v) := by
  rw [alternating_all hu]
  simp only [sum_range_succ,sum_range_zero,ordered_full hu,ordered_diag]
  norm_num [Nat.factorial]
  ring

lemma trace_two (hx : Degree 2 x) (y : State ι) :
    (∑ i, Fock.sq (wedge (ann i x) y)) =
      Fock.sq x * Fock.sq y + Fock.sq (wedge x y) - Fock.sq (rightCut x y) := by
  simp only [one_order (ann_deg hx _),sum_sub_distrib,← sum_mul,ann_trace hx]
  rw [two_order hx]
  unfold cutOverlap
  push_cast
  ring
end
end B26.Color.PairEnergy

namespace B26.Color.PairEnergy
open Finset B26.Fock
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι] {x y : State ι} {p n : ℕ}

lemma paired_energy (hx : Degree 2 x) (hy : Degree p y)
    (ho : p % 2 = 1) (hp : pairedOn x univ) :
    4 * Fock.sq (wedge x y) ≤ ((p:ℝ)+1) *
      (Fock.sq x * Fock.sq y + Fock.sq (wedge x y) - Fock.sq (rightCut x y)) := by
  have h := sum_le_sum (s:=univ) (fun s _ => row_bound hx hy ho hp s)
  rw [← mul_sum,sum_comm] at h
  simp only [← sq_eq] at h
  change Fock.sq ((2 : ℝ) • wedge x y) ≤ _ at h
  rw [sq_scale] at h
  have g := sum_le_sum (s:=univ) (fun i _ => insert_le i (wedge (ann i x) y))
  rw [trace_two hx] at g
  have a := h.trans (mul_le_mul_of_nonneg_left g (by positivity))
  linarith only [a]

theorem relative_pair (hd : Fintype.card ι = 2*n)
    (hx : Degree 2 x) (hy : Degree p y) (ho : p % 2 = 1)
    (nx : Fock.sq x = 1) (ny : Fock.sq y = 1) :
    4 * Fock.sq (wedge x y) ≤ ((p:ℝ)+1) *
      (1 + Fock.sq (wedge x y) - Fock.sq (rightCut x y)) := by
  cases p with
  | zero => omega
  | succ q =>
    have hs : separated x univ := by intro l hl; simp at hl
    obtain ⟨u,v,hu,hv,su,sv,e,a,_,hp⟩ :=
      paired_comparison hx hy nx ny hs (by rw [card_univ,hd])
    have h := paired_energy hu hv ho hp
    rw [su,sv,one_mul,e] at h
    exact h.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left a _) (by positivity))

end
end B26.Color.PairEnergy

namespace B26.Color.PairEnergy
open Finset B26.Fock
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι] {x y : State ι} {p q n : ℕ}

lemma left_scale (a : ℝ) (u v : State ι) :
    rightCut (a • u) v = a • rightCut u v := by
  funext b
  simp only [rightCut, Pi.smul_apply, Complex.real_smul, mul_sum,map_mul, Complex.conj_ofReal]
  refine sum_congr rfl fun _ _ => ?_
  ring

theorem creation (hd : Fintype.card ι = 2*n)
    (hx : Degree 2 x) (hy : Degree p y) (ho : p % 2 = 1) :
    4 * Fock.sq (wedge x y) ≤ ((p:ℝ)+1) *
      (2 * Fock.sq x * Fock.sq y - cutOverlap y x) := by
  rw [show 2 * Fock.sq x * Fock.sq y - cutOverlap y x =
      Fock.sq x * Fock.sq y + Fock.sq (wedge x y) - Fock.sq (rightCut x y) by
      rw [two_order hx];ring]
  by_cases h0 : x = 0
  · subst x; simp [wedge,Fock.sq,ip,rightCut]
  by_cases h1 : y = 0
  · subst y; simp [wedge,Fock.sq,ip,rightCut,cut]
  obtain ⟨u,hu,su,eu⟩ := normalized hx h0
  obtain ⟨v,hv,sv,ev⟩ := normalized hy h1
  have h := mul_le_mul_of_nonneg_left (relative_pair hd hu hv ho su sv)
    (mul_nonneg (sq_nn x) (sq_nn y))
  conv_lhs => rw [eu,ev,wedge_singleL,wedge_singleR,sq_scale,sq_scale,
    Real.sq_sqrt (sq_nn x),Real.sq_sqrt (sq_nn y)]
  conv_rhs =>
    arg 2
    arg 1
    arg 2
    rw [eu,ev,wedge_singleL,wedge_singleR,sq_scale,sq_scale,
      Real.sq_sqrt (sq_nn x),Real.sq_sqrt (sq_nn y)]
  conv_rhs =>
    arg 2
    arg 2
    rw [eu,ev,left_scale,rightCut_scale,sq_scale,sq_scale,
      Real.sq_sqrt (sq_nn x),Real.sq_sqrt (sq_nn y)]
  linarith only [h]

lemma odd_holes (hy : Degree p y) (hd : Fintype.card ι = p+q)
    (hp : p % 2 = 1) (hq : q % 2 = 1) :
    holes (holes y) = (-1:ℝ) • y := by
  have h : ip (holes (holes y)) y = (-1:ℝ)*Fock.sq y := by
    have hodd : Odd (q*p) := (Nat.odd_iff.mpr hq).mul (Nat.odd_iff.mpr hp)
    rw [← volume_left,wedge_swap (holes_degree hd hy) hy,hodd.neg_one_pow,
      neg_one_smul,Pi.neg_apply,Complex.neg_re,volume_right,neg_one_mul]
    rfl
  have hz : Fock.sq ((1:ℝ) • y + holes (holes y)) = 0 := by
    rw [sq_expand,holes_sq,holes_sq,ip_comm,h]
    ring
  rw [sq_zero_iff,one_smul,add_comm,← eq_neg_iff_add_eq_zero] at hz
  rwa [neg_one_smul]

theorem annihilation (hd : Fintype.card ι = 2*n) (hcard : Fintype.card ι = p+q)
    (hx : Degree 2 x) (hy : Degree p y) (hp : p % 2 = 1) :
    4 * Fock.sq (rightCut x y) ≤ ((q:ℝ)+1) * cutOverlap y x := by
  have hq : q % 2 = 1 := by omega
  have hy' := holes_degree hcard hy
  have m : Fock.sq (wedge x (holes y)) = Fock.sq (rightCut x y) := by
    have e := congrArg Fock.sq (cut_holes hy' x)
    rw [odd_holes hy hcard hp hq,rightCut_scale,sq_scale,holes_sq,swap_energy hy' hx] at e
    linarith only [e]
  have e := creation hd hx hy' hq
  rw [holes_sq,m] at e
  have z := two_order hx (holes y)
  rw [holes_sq,m,cut_holes hy,holes_sq,swap_energy hy hx] at z
  rw [show 2 * Fock.sq x * Fock.sq y - cutOverlap (holes y) x = cutOverlap y x by
    linarith only [z,two_order hx y]] at e
  exact e
end
end B26.Color.PairEnergy
