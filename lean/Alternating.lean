import Weighted

/-! Alternating sums of three contractions, and the two norm estimates
obtained by removing the alternating part of an array. -/
namespace B26.Color.ThreeSharp
open Finset B26.Fock
open scoped ComplexConjugate
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι]
variable {p : ℕ} {x y : State ι}

lemma cut_cut {p q : ℕ} {u v : State ι} (hu : Degree p u) (hv : Degree q v) (z : State ι) :
    rightCut u (rightCut v z) = ((-1:ℝ)^(p*q)) • rightCut v (rightCut u z) := by
  have e (w : State ι) : ip w (rightCut u (rightCut v z)) =
      ip w (((-1:ℝ)^(p*q)) • rightCut v (rightCut u z)) := by
    rw [cut_adjoint,cut_adjoint,ip_comm w,ip_smul,ip_comm _ w,cut_adjoint,cut_adjoint,
      ← wedge_assoc hv,wedge_swap hv hu,wedge_singleL,ip_smul,wedge_assoc hu,mul_comm q p]
  let a := rightCut u (rightCut v z)
  let b := ((-1:ℝ)^(p*q)) • rightCut v (rightCut u z)
  have hz : Fock.sq ((-1:ℝ) • b + a) = 0 := by
    change ip ((-1:ℝ) • b + a) ((-1:ℝ) • b + a) = 0
    rw [ip_add,ip_smul,ip_comm b,ip_comm a,e]
    ring
  have h := (sq_zero_iff _).mp hz
  rwa [neg_one_smul,add_comm,← sub_eq_add_neg,sub_eq_zero] at h

lemma cut_even {q : ℕ} {u v : State ι} (hu : Degree 2 u) (hv : Degree q v) (z : State ι) :
    rightCut u (rightCut v z) = rightCut v (rightCut u z) := by
  rw [cut_cut hu hv,(even_two_mul q).neg_one_pow,one_smul]

omit [LinearOrder ι] in
lemma ext_ip {a b : State ι} (h : ∀ w, ip w a = ip w b) : a = b := by
  have hz : Fock.sq ((-1:ℝ) • b + a) = 0 := by
    change ip ((-1:ℝ) • b + a) ((-1:ℝ) • b + a) = 0
    rw [ip_add,ip_smul,ip_comm b,ip_comm a,h]
    ring
  have e := (sq_zero_iff _).mp hz
  rwa [neg_one_smul,add_comm,← sub_eq_add_neg,sub_eq_zero] at e

/-- Move a creation through a contraction by an even form. -/
lemma cut_cre {k : ℕ} {v : State ι} (hv : Degree k v) (hk : Even k) (i : ι) (z : State ι) :
    rightCut v (cre i z) = cre i (rightCut v z) + rightCut (ann i v) z := by
  apply ext_ip
  intro w
  rw [cut_adjoint,ip_comm _ (cre i z),adjoint,ann_wedge hv,ip_comm z,ip_add,hk.neg_one_pow,
    one_smul,ip_comm w,ip_add,adjoint,ip_comm _ (ann i w),ip_comm _ w,cut_adjoint,cut_adjoint]
  ring

lemma cut_cre_odd {k : ℕ} {v : State ι} (hv : Degree k v) (hk : Odd k) (i : ι) (z : State ι) :
    rightCut v (cre i z) = (-1:ℝ) • cre i (rightCut v z) + rightCut (ann i v) z := by
  apply ext_ip
  intro w
  rw [cut_adjoint,ip_comm _ (cre i z),adjoint,ann_wedge hv,ip_comm z,ip_add,hk.neg_one_pow,
    show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by simp,Complex.coe_smul,ip_smul,
    ip_comm w,ip_add,ip_smul,adjoint,ip_comm _ (ann i w),ip_comm _ w,cut_adjoint,cut_adjoint]
  ring

/-- The cyclic sum of the three terms with a fixed triple of orbitals. -/
def cyclic (y x : State ι) (i j k : ι) : State ι :=
  rightCut (ann k (ann j y)) (rightCut (ann i y) x) +
  rightCut (ann i (ann k y)) (rightCut (ann j y) x) +
  rightCut (ann j (ann i y)) (rightCut (ann k y) x)

omit [LinearOrder ι] in
lemma sq_three (a b c : State ι) : Fock.sq (a+b+c) =
    Fock.sq a + Fock.sq b + Fock.sq c + 2*ip a b + 2*ip b c + 2*ip c a := by
  have h (u v : State ι) : Fock.sq (u+v) = Fock.sq u + 2*ip u v + Fock.sq v := by
    simpa only [one_smul,one_pow,mul_one] using sq_expand 1 u v
  rw [h,h,ip_add,ip_comm a c]
  ring

omit [LinearOrder ι] in
lemma sq_three_le (a b c : State ι) :
    Fock.sq (a+b+c) ≤ 3*(Fock.sq a + Fock.sq b + Fock.sq c) := by
  have h (u v : State ι) : 2*ip u v ≤ Fock.sq u + Fock.sq v := by
    have e := sq_nn ((-1:ℝ) • u + v)
    rw [sq_expand] at e
    linarith only [e]
  rw [sq_three]
  linarith only [h a b,h b c,h c a]

omit [LinearOrder ι] in
lemma sum_cycle (f : ι → ι → ι → ℝ) : ∑ i, ∑ j, ∑ k, f j k i = ∑ i, ∑ j, ∑ k, f i j k := by
  calc
    _ = ∑ j, ∑ i, ∑ k, f j k i := sum_comm
    _ = _ := sum_congr rfl fun j _ => sum_comm

/-- The alternating energy over unordered triples. -/
def altEnergy (y x : State ι) : ℝ := (∑ i, ∑ j, ∑ k, Fock.sq (cyclic y x i j k))/6

/-- The energy of all double contractions following a single one. -/
def tripleEnergy (y x : State ι) : ℝ := ∑ i, firstMoment y (rightCut (ann i y) x)

/-- The sum of products after each single contraction. -/
def returnEnergy (y x : State ι) : ℝ := ∑ i, Fock.sq (wedge y (rightCut (ann i y) x))

/-- The double single-contraction energy in terms of the other energies. -/
lemma return_sum (hy : Degree 3 y) (hn : Fock.sq y = 1) (hx : rightCut y x = 0) :
    ∑ i, ∑ j, Fock.sq (rightCut (ann j y) (rightCut (ann i y) x)) =
      returnEnergy y x + tripleEnergy y x - cutOverlap x y := by
  have each (i : ι) : ∑ j, Fock.sq (rightCut (ann j y) (rightCut (ann i y) x)) =
      Fock.sq (wedge y (rightCut (ann i y) x)) + firstMoment y (rightCut (ann i y) x) -
        Fock.sq (rightCut (ann i y) x) := by
    have z : rightCut y (rightCut (ann i y) x) = 0 := by
      rw [← cut_even (ann_deg hy i) hy,hx]
      funext s; simp [rightCut,cut]
    have o := three_order hy (rightCut (ann i y) x)
    rw [z,(sq_zero_iff _).mpr rfl,← firstMoment,hn] at o
    unfold cutOverlap at o
    linarith only [o]
  simp only [each,sum_add_distrib,sum_sub_distrib]
  rfl

lemma triple_sum (y x : State ι) :
    ∑ i, ∑ j, ∑ k, Fock.sq (rightCut (ann k (ann j y)) (rightCut (ann i y) x)) =
      2*tripleEnergy y x := by
  simp only [tripleEnergy,firstMoment,ordered,← cut_adjoint,Fock.sq,mul_sum]
  exact sum_congr rfl fun i _ => by ring

lemma cross_sum (y x : State ι) :
    altEnergy y x = tripleEnergy y x -
      ∑ i, ∑ j, ∑ k, ip (rightCut (ann k (ann j y)) (rightCut (ann i y) x))
        (rightCut (ann k (ann i y)) (rightCut (ann j y) x)) := by
  let A (i j k : ι) := rightCut (ann k (ann j y)) (rightCut (ann i y) x)
  have neg (i j : ι) (z : State ι) : rightCut (ann i (ann j y)) z =
      (-1:ℝ) • rightCut (ann j (ann i y)) z := by
    rw [eq_neg_of_add_eq_zero_left (ann_anti i j y),← neg_one_smul ℝ,scaleCut]
  have e (i j k : ι) : Fock.sq (cyclic y x i j k) =
      Fock.sq (A i j k) + Fock.sq (A j k i) + Fock.sq (A k i j) +
        2*ip (A i j k) (A j k i) + 2*ip (A j k i) (A k i j) + 2*ip (A k i j) (A i j k) :=
    sq_three _ _ _
  have s1 (f : ι → ι → ι → ℝ) : ∑ i, ∑ j, ∑ k, f k i j = ∑ i, ∑ j, ∑ k, f i j k := by
    rw [← sum_cycle (fun i j k => f k i j)]
  have c (i j k : ι) : ip (A i j k) (A j k i) =
      -ip (rightCut (ann k (ann j y)) (rightCut (ann i y) x))
        (rightCut (ann k (ann i y)) (rightCut (ann j y) x)) := by
    unfold A
    rw [neg i k,ip_comm,ip_smul,ip_comm]
    ring
  unfold altEnergy
  simp only [e,sum_add_distrib,← mul_sum]
  rw [sum_cycle (fun i j k => Fock.sq (A i j k)),s1 (fun i j k => Fock.sq (A i j k)),
    sum_cycle (fun i j k => ip (A i j k) (A j k i)),s1 (fun i j k => ip (A i j k) (A j k i)),
    show ∑ i, ∑ j, ∑ k, Fock.sq (A i j k) = 2*tripleEnergy y x from triple_sum y x]
  simp only [c,sum_neg_distrib]
  ring

/-- The square of the sum of all contractions followed by their adjoints. -/
theorem double_energy (hy : Degree 3 y) (hn : Fock.sq y = 1) (hx : rightCut y x = 0)
    (hd : ∀ i j, i ≠ j → innerC (ann i y) (ann j y) = 0) :
    Fock.sq (∑ i, wedge (ann i y) (rightCut (ann i y) x)) =
      returnEnergy y x - (cutOverlap x y - ∑ i, Fock.sq (ann i y)*Fock.sq (rightCut (ann i y) x))
        + altEnergy y x := by
  let U (i : ι) := rightCut (ann i y) x
  have hi := fun i => ann_deg hy i
  have full (i j : ι) : ordered 2 (ann i y) (ann j y) (U i) (U j) =
      if i = j then 2*Fock.sq (ann i y)*Fock.sq (U i) else 0 := by
    have o := normal_order (hi i) (hi j) (le_refl 2) (vacuum : State ι) (vacuum : State ι)
    by_cases h : i = j
    · subst j
      rw [if_pos rfl,ordered_full (hi i)]
      norm_num [Nat.factorial]
    · rw [if_neg h]
      have a (k l : ι) : ip (wedge (ann l (ann k (ann i y)))
          (rightCut (ann l (ann k (ann j y))) (U i))) (U j) =
          (innerC (ann l (ann k (ann i y))) (ann l (ann k (ann j y))) *
            innerC (U i) (U j)).re := by
        have d0 (m : ι) : Degree 0 (ann l (ann k (ann m y))) := ann_deg (ann_deg (hi m) k) l
        have r (m : ι) (z : State ι) : rightCut (ann l (ann k (ann m y))) z =
            conj (ann l (ann k (ann m y)) ∅) • z := by
          apply ext_ip
          intro w
          rw [cut_adjoint,wedge_empty (d0 m)]
          simp only [ip,Pi.smul_apply,smul_eq_mul,map_mul]
          exact sum_congr rfl fun s _ => by congr 1; ring
        rw [ip_comm,← ip_comm,← cut_adjoint,r,r,innerC_empty (d0 i)]
        simp only [innerC,mul_sum,Complex.re_sum,ip,Pi.smul_apply,smul_eq_mul,map_mul,
          starRingEnd_self_apply]
        exact sum_congr rfl fun s _ => by congr 1; ring
      simp only [ordered,a]
      have tc : ∑ k, ∑ l, innerC (ann l (ann k (ann i y))) (ann l (ann k (ann j y))) =
          2*innerC (ann i y) (ann j y) := by
        have g (q : ℕ) {u : State ι} (hu : Degree q u) (v : State ι) :
            ∑ i, innerC (ann i u) (ann i v) = (q:ℂ)*innerC u v := by
          let V : Frame ι := ⟨fun i j => if i = j then 1 else 0,by simp [apply_ite],by
            intro j k; simp [apply_ite (fun z : ℂ => conj z),eq_comm]⟩
          have cutV (i : ι) (z : State ι) : V.cut i z = ann i z := by
            simp [V,Frame.cut,annihilate,apply_ite (fun z : ℂ => conj z),ite_smul]
          simpa only [cutV] using V.trace_c hu v
        simp only [fun k => g 1 (ann_deg (hi i) k),Nat.cast_one,one_mul,g 2 (hi i),
          Nat.cast_ofNat]
      have := congrArg (fun z => (z*innerC (U i) (U j)).re) tc
      simp only [sum_mul,Complex.re_sum,hd i j h,mul_zero,zero_mul,
        Complex.zero_re] at this
      exact this
  have term (i j : ι) : ip (wedge (ann i y) (U i)) (wedge (ann j y) (U j)) =
      (if i = j then Fock.sq (ann i y)*Fock.sq (U i) else 0) -
      (∑ k, ip (rightCut (ann k (ann j y)) (U i)) (rightCut (ann k (ann i y)) (U j))) +
      Fock.sq (rightCut (ann j y) (U i)) := by
    rw [normal_order (hi i) (hi j) (le_refl 2)]
    simp only [sum_range_succ,sum_range_zero,full,normalCoeff]
    have o1 : ordered 1 (ann i y) (ann j y) (U i) (U j) =
        ∑ k, ip (rightCut (ann k (ann j y)) (U i)) (rightCut (ann k (ann i y)) (U j)) := by
      simp only [ordered,← cut_adjoint]
    have o0 : ordered 0 (ann i y) (ann j y) (U i) (U j) =
        Fock.sq (rightCut (ann j y) (U i)) := by
      rw [ordered,← cut_adjoint]
      unfold U
      rw [cut_even (hi i) (hi j)]
      rfl
    rw [o1,o0]
    norm_num [Nat.factorial]
    split <;> ring
  have e : Fock.sq (∑ i, wedge (ann i y) (U i)) =
      ∑ i, ∑ j, ip (wedge (ann i y) (U i)) (wedge (ann j y) (U j)) := by
    rw [Fock.sq,ip_sum]
    exact sum_congr rfl fun i _ => by
      rw [ip_comm,ip_sum]
      exact sum_congr rfl fun j _ => ip_comm _ _
  have last : ∑ i, ∑ j, Fock.sq (rightCut (ann j y) (U i)) =
      returnEnergy y x + tripleEnergy y x - cutOverlap x y := return_sum hy hn hx
  change Fock.sq (∑ i, wedge (ann i y) (U i)) = _
  rw [e]
  simp only [term,sum_add_distrib,sum_sub_distrib,last,sum_ite_eq,mem_univ,if_true]
  rw [cross_sum y x]
  ring

/-- The total overlap bounds the preceding square from below. -/
theorem return_lower (hy : Degree 3 y) (hn : Fock.sq y = 1) (hx : rightCut y x = 0)
    (nx : Fock.sq x = 1) (hd : ∀ i j, i ≠ j → innerC (ann i y) (ann j y) = 0) :
    (cutOverlap x y)^2 +
      (cutOverlap x y - ∑ i, Fock.sq (ann i y)*Fock.sq (rightCut (ann i y) x)) -
        altEnergy y x ≤ returnEnergy y x := by
  have h := ip_sq x (∑ i, wedge (ann i y) (rightCut (ann i y) x))
  rw [nx,one_mul,double_energy hy hn hx hd] at h
  have e : ip x (∑ i, wedge (ann i y) (rightCut (ann i y) x)) = cutOverlap x y := by
    rw [ip_comm,ip_sum]
    exact sum_congr rfl fun i _ => by rw [← cut_adjoint]; rfl
  rw [e] at h
  linarith only [h]

omit [Fintype ι] in
lemma creScale (i : ι) (a : ℝ) (z : State ι) : cre i (a • z) = a • cre i z := by
  rw [← Complex.coe_smul,cre_scale,Complex.coe_smul]

/-- The fully alternating part of the array is orthogonal to the array
of single creations. -/
theorem alternating_gain (hy : Degree 3 y) (hx : Degree p x) (hp : 4 ≤ p)
    (hz : rightCut y x = 0) {m : ℝ} (hm : 2*m = (Fintype.card ι:ℝ)-p+3) (hm0 : 0 < m) :
    2*(∑ i, ∑ j, Fock.sq (rightCut (ann j y) (rightCut (ann i y) x))) ≤
      m*(tripleEnergy y x - altEnergy y x/3) := by
  let U (i : ι) := rightCut (ann i y) x
  let D (j i : ι) := rightCut (ann j y) (U i)
  let V (i j k : ι) := rightCut (ann k (ann j y)) (U i)
  let W (i j k : ι) := (-1:ℝ) • cre j (D k i) + cre k (D j i)
  let N := ∑ i, ∑ j, Fock.sq (D j i)
  have hi := fun i => ann_deg hy i
  have sym (i j : ι) : D i j = D j i := cut_even (hi i) (hi j) x
  have du (i : ι) : Degree (p-2) (U i) :=
    rightCut_degree (hi i) (by rw [Nat.add_sub_of_le (by omega)]; exact hx)
  have dd (i j : ι) : Degree (p-4) (D j i) :=
    rightCut_degree (hi j) (by rw [show 2+(p-4) = p-2 by omega]; exact du i)
  have z (i : ι) : rightCut y (U i) = 0 := by
    unfold U
    rw [← cut_even (hi i) hy,hz]
    funext s; simp [rightCut,cut]
  have ww : ∑ i, ∑ j, ∑ k, Fock.sq (W i j k) = 4*m*N := by
    have a (i : ι) : ∑ j, ∑ k, Fock.sq (W i j k) = 4*m*∑ j, Fock.sq (D j i) := by
      have h := double_cre (p-4) (fun j => D j i) (dd i) (fun u => by
        rw [cut_pull hy (by decide),z i]
        simp [ip])
      rw [Nat.cast_sub hp] at h
      refine h.trans ?_
      rw [show (Fintype.card ι:ℝ)-((p:ℝ)-(4:ℕ))-1 = 2*m by rw [hm]; push_cast; ring]
      ring
    simp only [a,← mul_sum]
    rfl
  have wv : ∑ i, ∑ j, ∑ k, ip (W i j k) (V i j k) = -4*N := by
    have a (i : ι) : ∑ j, ∑ k, ip (W i j k) (V i j k) = -4*∑ j, Fock.sq (D j i) := by
      have h := double_join hy (by decide) (by decide) (U i)
      refine h.trans ?_
      unfold cutOverlap
      push_cast
      ring
    simp only [a,← mul_sum]
    rfl
  have vv : ∑ i, ∑ j, ∑ k, Fock.sq (V i j k) = 2*tripleEnergy y x := triple_sum y x
  have cc : ∑ i, ∑ j, ∑ k, Fock.sq (cyclic y x i j k) = 6*altEnergy y x := by
    unfold altEnergy
    ring
  have cs (i j k : ι) : cyclic y x i j k = V i j k + V j k i + V k i j := rfl
  have cinv (i j k : ι) : cyclic y x j k i = cyclic y x i j k := by
    rw [cs,cs]; abel
  have third (A : ι → ι → ι → State ι) :
      3*∑ i, ∑ j, ∑ k, ip (A i j k) (cyclic y x i j k) =
        ∑ i, ∑ j, ∑ k, ip (A i j k + A j k i + A k i j) (cyclic y x i j k) := by
    let f (i j k : ι) := ip (A i j k) (cyclic y x i j k)
    have h1 := sum_cycle f
    have h2 := sum_cycle (fun i j k => f j k i)
    have g1 (i j k : ι) : ip (A j k i) (cyclic y x i j k) = f j k i := by
      unfold f; rw [← cinv i j k]
    have g2 (i j k : ι) : ip (A k i j) (cyclic y x i j k) = f k i j := by
      unfold f; rw [← cinv k i j]
    simp only [ip_add,g1,g2,sum_add_distrib]
    change ∑ i, ∑ j, ∑ k, f k i j = _ at h2
    rw [h2,h1]
    change 3*∑ i, ∑ j, ∑ k, f i j k = _
    ring
  have vc : ∑ i, ∑ j, ∑ k, ip (V i j k) (cyclic y x i j k) = 2*altEnergy y x := by
    have h := third V
    simp only [← cs] at h
    change _ = ∑ i, ∑ j, ∑ k, Fock.sq (cyclic y x i j k) at h
    rw [cc] at h
    linarith only [h]
  have wc : ∑ i, ∑ j, ∑ k, ip (W i j k) (cyclic y x i j k) = 0 := by
    have h := third W
    have w0 (i j k : ι) : W i j k + W j k i + W k i j = 0 := by
      unfold W
      rw [sym i j,sym k i,sym k j]
      simp only [neg_one_smul]
      abel
    simp only [w0] at h
    have : ∑ i : ι, ∑ j : ι, ∑ k : ι, ip (0 : State ι) (cyclic y x i j k) = 0 := by simp [ip]
    rw [this] at h
    linarith only [h]
  have nn : 0 ≤ ∑ i, ∑ j, ∑ k,
      Fock.sq (W i j k + m • ((-(1/3):ℝ) • cyclic y x i j k + V i j k)) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nn _
  have ex (i j k : ι) :
      Fock.sq (W i j k + m • ((-(1/3):ℝ) • cyclic y x i j k + V i j k)) =
      Fock.sq (W i j k) + 2*m*(ip (W i j k) (V i j k) -
        1/3*ip (W i j k) (cyclic y x i j k)) +
      m^2*(1/9*Fock.sq (cyclic y x i j k) - 2/3*ip (V i j k) (cyclic y x i j k) +
        Fock.sq (V i j k)) := by
    rw [add_comm,sq_expand,sq_expand,ip_comm _ (W i j k)]
    have a : ip (W i j k) ((-(1/3):ℝ) • cyclic y x i j k + V i j k) =
        -(1/3)*ip (W i j k) (cyclic y x i j k) + ip (W i j k) (V i j k) := by
      rw [ip_comm,ip_add,ip_smul,ip_comm _ (W i j k),ip_comm _ (W i j k)]
    rw [a,ip_comm (cyclic y x i j k)]
    ring
  simp only [ex,sum_add_distrib,sum_sub_distrib,← mul_sum,ww,wv,vv,cc,vc,wc] at nn
  change 2*N ≤ _
  apply le_of_mul_le_mul_left _ hm0
  linarith only [nn]

lemma cut_one_le {v : State ι} (hv : Degree 1 v) (z : State ι) :
    Fock.sq (rightCut v z) ≤ Fock.sq v * Fock.sq z := by
  have h := sq_nn (wedge v z)
  rw [single_order hv] at h
  linarith only [h]

lemma moment_le (hy : Degree 3 y) (hn : Fock.sq y = 1) (z : State ι) :
    firstMoment y z ≤ 3*Fock.sq z := by
  have h := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ =>
    cut_one_le (ann_deg (ann_deg hy i) j) z
  have a : ∑ i, ∑ j, Fock.sq (ann j (ann i y)) = 6 := by
    simp_rw [fun i => ann_trace (ann_deg hy i),← mul_sum,ann_trace hy,hn]
    norm_num
  simp only [← sum_mul,a] at h
  simp only [firstMoment,ordered,← cut_adjoint]
  change ∑ i, ∑ j, Fock.sq (rightCut (ann j (ann i y)) z) ≤ _ at h
  unfold Fock.sq at h ⊢
  linarith only [h]

/-- A complementary bound, needed when there are only four holes. -/
theorem alternating_small (hy : Degree 3 y) (hn : Fock.sq y = 1) (hx : Degree p x)
    (hp : 2 ≤ p) (hz : rightCut y x = 0) {w F : ℝ}
    (hw : 2*w = (Fintype.card ι:ℝ)-p+1) (hw0 : 0 < w) (hF : Bound ι 3 (p-1) F) :
    (1-2/w)^2*altEnergy y x ≤ 3*(F+2)*(firstMoment y x - 2/w*cutOverlap x y) := by
  let U (i : ι) := rightCut (ann i y) x
  let B := residue w y x
  have hi := fun i => ann_deg hy i
  have c0 (v : State ι) : rightCut v (0:State ι) = 0 := by funext s; simp [rightCut,cut]
  have cadd (v a b : State ι) : rightCut v (a+b) = rightCut v a + rightCut v b := by
    funext s
    simp only [rightCut,cut,Pi.add_apply,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    split <;> ring
  have cz (i : ι) : cre i (0:State ι) = 0 := by funext s; simp [cre]
  have sym (i j : ι) : rightCut (ann i y) (U j) = rightCut (ann j y) (U i) :=
    cut_even (hi i) (hi j) x
  have zu (i : ι) : rightCut y (U i) = 0 := by
    unfold U
    rw [← cut_even (hi i) hy,hz,c0]
  have db (i j : ι) : Degree (p-1) (B i j) := by
    have d2 (i j : ι) : Degree (p-1) (cre i (U j)) := by
      have h := cre_deg (rightCut_degree (p:=2) (q:=p-2) (hi j)
        (by rw [Nat.add_sub_of_le hp]; exact hx)) i
      rwa [show p-2+1 = p-1 by omega] at h
    have d1 : Degree (p-1) (rightCut (ann j (ann i y)) x) :=
      rightCut_degree (ann_deg (hi i) j) (by rw [show 1+(p-1) = p by omega]; exact hx)
    intro s hs
    change (w⁻¹ • ((-1:ℝ) • cre i (U j) + cre j (U i)) + rightCut (ann j (ann i y)) x) s = 0
    simp only [Pi.add_apply,Pi.smul_apply,d2 i j s hs,d2 j i s hs,d1 s hs,smul_zero,add_zero]
  have zb (i j : ι) : rightCut y (B i j) = 0 := by
    change rightCut y (w⁻¹ • ((-1:ℝ) • cre i (U j) + cre j (U i)) +
      rightCut (ann j (ann i y)) x) = 0
    rw [cadd,rightCut_scale,cadd,rightCut_scale,cut_cre_odd hy (by decide),
      cut_cre_odd hy (by decide),zu,zu,cz,cz,smul_zero,zero_add,zero_add,sym i j,
      cut_cut hy (ann_deg (hi i) j),hz,c0,smul_zero,add_zero,neg_one_smul,neg_add_cancel,
      smul_zero]
  have neg (i j : ι) (z : State ι) : rightCut (ann i (ann j y)) z =
      (-1:ℝ) • rightCut (ann j (ann i y)) z := by
    rw [eq_neg_of_add_eq_zero_left (ann_anti i j y),← neg_one_smul ℝ,scaleCut]
  have dB (i j k : ι) : rightCut (ann i y) (B j k) =
      w⁻¹ • ((-1:ℝ) • (cre j (rightCut (ann i y) (U k)) + rightCut (ann j (ann i y)) (U k)) +
        (cre k (rightCut (ann i y) (U j)) + (-1:ℝ) • rightCut (ann i (ann k y)) (U j))) +
        rightCut (ann k (ann j y)) (U i) := by
    change rightCut (ann i y) (w⁻¹ • ((-1:ℝ) • cre j (U k) + cre k (U j)) +
      rightCut (ann k (ann j y)) x) = _
    rw [cadd,rightCut_scale,cadd,rightCut_scale,cut_cre (hi i) (by decide),
      cut_cre (hi i) (by decide),cut_even (hi i) (ann_deg (hi j) k),neg k i]
  have cyc (i j k : ι) : rightCut (ann i y) (B j k) + rightCut (ann j y) (B k i) +
      rightCut (ann k y) (B i j) = (1-2/w) • cyclic y x i j k := by
    rw [dB,dB,dB,sym j i,sym k i,sym k j]
    unfold cyclic
    change _ = (1-2/w) • (rightCut (ann k (ann j y)) (U i) + rightCut (ann i (ann k y)) (U j) +
      rightCut (ann j (ann i y)) (U k))
    generalize rightCut (ann k (ann j y)) (U i) = a
    generalize rightCut (ann i (ann k y)) (U j) = b
    generalize rightCut (ann j (ann i y)) (U k) = c
    rw [show (1-2/w) = 1+(-2)*w⁻¹ by ring]
    module
  have le (i j k : ι) := sq_three_le (rightCut (ann i y) (B j k))
    (rightCut (ann j y) (B k i)) (rightCut (ann k y) (B i j))
  have tot := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ =>
    sum_le_sum (s:=univ) fun k _ => le i j k
  simp only [cyc,sq_scale,← mul_sum,sum_add_distrib] at tot
  let f (i j k : ι) := Fock.sq (rightCut (ann i y) (B j k))
  have h1 := sum_cycle f
  have h2 := sum_cycle (fun i j k => f j k i)
  change ∑ i, ∑ j, ∑ k, f k i j = _ at h2
  change _ ≤ 3*(∑ i, ∑ j, ∑ k, f i j k + ∑ i, ∑ j, ∑ k, f j k i +
    ∑ i, ∑ j, ∑ k, f k i j) at tot
  rw [h2,h1] at tot
  have each (j k : ι) : ∑ i, f i j k ≤ (F+2)*Fock.sq (B j k) := by
    have o := three_order hy (B j k)
    rw [zb,(sq_zero_iff _).mpr rfl,← firstMoment,hn] at o
    have m := moment_le hy hn (B j k)
    have b := hF y (B j k) hy (db j k)
    rw [hn] at b
    change cutOverlap (B j k) y ≤ _
    linarith only [o,m,b]
  have sw : ∑ i, ∑ j, ∑ k, f i j k = ∑ j, ∑ k, ∑ i, f i j k := by
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_comm
  have g := sum_le_sum (s:=univ) fun j _ => sum_le_sum (s:=univ) fun k _ => each j k
  rw [← sw] at g
  simp only [← mul_sum] at g
  change _ ≤ (F+2)*∑ i, ∑ j, Fock.sq (residue w y x i j) at g
  rw [residue_sum hy hx hp hz hw hw0] at g
  unfold altEnergy
  linarith only [tot,g]

end
end B26.Color.ThreeSharp
