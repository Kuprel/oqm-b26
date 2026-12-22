import B26.Newton

/-!
Two binomial formulas obtained from one terminating weighted sum.
The proof uses the consecutive term ratio to telescope its first moment.
-/
namespace B26.Color.Ladder
open Finset
noncomputable section

def fracSeq (c b : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => fracSeq c b k * ((b-k) / (b+c+k+1))

def dimSeq (c : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => dimSeq c k * ((c+k) / ((k:ℝ)+1))^2

def multSeq (c : ℝ) (k : ℕ) : ℝ := (c + 2*k) / c * dimSeq c k

def termSeq (c b : ℝ) (n k : ℕ) := dimSeq c k * fracSeq c n k * fracSeq c b k

def totalSeq (c b : ℝ) (n : ℕ) :=
  ∑ k ∈ range (n+1), multSeq c k * (fracSeq c n k * fracSeq c b k)

def currentSeq (c b : ℝ) (n k : ℕ) :=
  (k:ℝ)^2 * (c+b+k) * (c+n+k) * termSeq c b n k

lemma current_step {c b : ℝ} {n k : ℕ} (hc : 0 < c)
    (hb : b+c+k+1 ≠ 0) :
    currentSeq c b n (k+1) =
      (c+k)^2 * (b-k) * ((n:ℝ)-k) * termSeq c b n k := by
  unfold currentSeq termSeq
  rw [dimSeq,fracSeq,fracSeq]
  push_cast
  rw [show c+b+((k:ℝ)+1)=b+c+k+1 by ring,
      show c+n+((k:ℝ)+1)=(n:ℝ)+c+k+1 by ring]
  field_simp

lemma frac_back {c : ℝ} (hc : 0 < c) (n k : ℕ) :
    (((n:ℝ)+1)*(c+n+1)) * fracSeq c n k =
      (((n:ℝ)+1-k)*(c+n+1+k)) * fracSeq c ((n:ℝ)+1) k := by
  induction k with
  | zero => simp [fracSeq]
  | succ k ih =>
    rw [fracSeq,fracSeq]
    push_cast
    rw [← mul_assoc,ih]
    field_simp
    ring

lemma current_delta {c b : ℝ} {n k : ℕ} (hc : 0 < c)
    (hb : b+c+k+1 ≠ 0) :
    c * ((n:ℝ)+1)^2 * (c+n+1+b) *
        (multSeq c k * (fracSeq c (n+1:ℕ) k * fracSeq c b k)) -
      c * (c+n+1) * ((n:ℝ)+1+b) * ((n:ℝ)+1) *
        (multSeq c k * (fracSeq c n k * fracSeq c b k)) =
      currentSeq c b (n+1) k - currentSeq c b (n+1) (k+1) := by
  rw [current_step hc hb]
  unfold multSeq currentSeq termSeq
  push_cast
  field_simp
  linear_combination
    -(c+2*k) * ((n:ℝ)+1+b) * dimSeq c k * fracSeq c b k * (frac_back hc n k)

lemma frac_hit {c : ℝ} (_hc : 0 < c) (n : ℕ) :
    fracSeq c n (n+1) = 0 := by simp [fracSeq]

lemma total_step {c b : ℝ} (hc : 0 < c) (n : ℕ)
    (hb : ∀ k ≤ n, b+c+k+1 ≠ 0) :
    ((n:ℝ)+1)*(c+n+1+b)*totalSeq c b (n+1) =
      (c+n+1)*((n:ℝ)+1+b)*totalSeq c b n := by
  have e : (∑ k ∈ range (n+1+1), (currentSeq c b (n+1) k -
      currentSeq c b (n+1) (k+1))) = 0 := by
    rw [sum_range_sub']
    simp only [currentSeq,Nat.cast_zero,zero_pow (by decide : 2 ≠ 0),zero_mul,termSeq,
      frac_hit hc,mul_zero,sub_zero]
  have hn : 0 < (n:ℝ)+1 := by positivity
  apply mul_left_cancel₀ (mul_pos hc hn).ne'
  apply sub_eq_zero.mp
  have el : totalSeq c b n = ∑ k ∈ range (n+1+1),
      multSeq c k * (fracSeq c n k * fracSeq c b k) := by
    rw [sum_range_succ,frac_hit hc,zero_mul,mul_zero,add_zero]
    rfl
  rw [el,totalSeq]
  simp only [mul_sum]
  rw [← sum_sub_distrib]
  refine Eq.trans ?_ e
  refine sum_congr rfl fun k hk => ?_
  by_cases h : k ≤ n
  · rw [← current_delta hc (hb k h)]
    ring
  have eq : k = n+1 := by simp at hk; omega
  subst k
  have hz : currentSeq c b (n+1) (n+1+1) = 0 := by
    unfold currentSeq termSeq
    rw [frac_hit hc,mul_zero,zero_mul,mul_zero]
  rw [hz,sub_zero,frac_hit hc,zero_mul,mul_zero,mul_zero,mul_zero,sub_zero]
  unfold multSeq currentSeq termSeq
  push_cast
  field_simp
  ring

end
end B26.Color.Ladder

/-! The same weights expand Yang’s constant and the binomial at each even mode. -/
namespace B26.Color.Ladder
open Finset
noncomputable section

lemma total_zero {c : ℝ} (hc : 0 < c) (b : ℝ) : totalSeq c b 0 = 1 := by
  simp [totalSeq,multSeq,dimSeq,fracSeq,hc.ne']

lemma total_yang {c : ℕ} (hc : 0 < c) (a b : ℕ) :
    totalSeq c b a = yang a b c := by
  have hc' : 0 < (c:ℝ) := by exact_mod_cast hc
  induction a with
  | zero =>
    rw [total_zero hc',yang_choose]
    simp
  | succ a ih =>
    have h := total_step (b:=(b:ℝ)) hc' a (fun _ _ => by positivity)
    rw [ih] at h
    apply mul_left_cancel₀ (show ((a:ℝ)+1)*(c+a+1+b) ≠ 0 by positivity)
    rw [h]
    unfold yang
    rw [show a+1+b=a+b+1 by omega,show a+1+c=a+c+1 by omega,
        show a+b+1+c=a+b+c+1 by omega]
    simp only [fac_succ,Nat.cast_add]
    have ha := fac_pos a
    have hb := fac_pos b
    have hd := fac_pos c
    have ht := fac_pos (a+b+c)
    field_simp
    ring

def stretch (c j : ℕ) : ℕ → ℝ
  | 0 => 1
  | n+1 => stretch c j n * ((((j:ℝ)-n)+c-1/2) / ((j:ℝ)-n-1/2))

lemma stretch_step (c j n : ℕ) :
    stretch c (j+1) (n+1) =
      stretch c j n * (((j:ℝ)+c+1/2) / ((j:ℝ)+1/2)) := by
  induction n with
  | zero =>
    simp only [stretch, Nat.cast_add, Nat.cast_one, Nat.cast_zero,sub_zero]
    rw [show (j:ℝ)+1+c-1/2=j+c+1/2 by ring,show (j:ℝ)+1-1/2=j+1/2 by ring]
  | succ n ih =>
    conv_lhs => rw [stretch,ih]
    conv_rhs => arg 1; rw [stretch]
    push_cast
    rw [add_sub_add_right_eq_sub,mul_right_comm]

lemma total_stretch {c : ℕ} (hc : 0 < c) (j n : ℕ) (h : n ≤ j) :
    totalSeq c (-(c:ℝ)-j-1/2) n = ((c+n).choose n:ℝ) * stretch c j n := by
  have hc' : 0 < (c:ℝ) := by exact_mod_cast hc
  induction n with
  | zero => simp [total_zero hc', stretch]
  | succ n ih =>
    have hn : (n:ℝ)+1 ≤ j := by exact_mod_cast h
    have hb : ∀ k ≤ n, -(c:ℝ)-j-1/2+c+k+1 ≠ 0 := by
      intro k hk
      have hu : (k:ℝ) ≤ n := by exact_mod_cast hk
      linarith
    have eq := total_step hc' n hb
    rw [ih (by omega)] at eq
    apply mul_left_cancel₀ (show ((n:ℝ)+1)*(c+n+1+(-(c:ℝ)-j-1/2)) ≠ 0 from
      mul_ne_zero (by positivity) (by linarith))
    rw [eq,stretch,← Nat.add_assoc c n 1]
    have eh : ((c+n+1).choose (n+1):ℝ) * ((n:ℝ)+1) =
        ((c:ℝ)+n+1)*(c+n).choose n := by
      exact_mod_cast (Nat.add_one_mul_choose_eq (c+n) n).symm
    have hd : (j:ℝ)-n-1/2 ≠ 0 := by linarith
    refine Eq.trans (b:= -(((c+n+1).choose (n+1):ℝ) * ((n:ℝ)+1)) *
      (stretch c j n * (((j:ℝ)-n+c-1/2)/((j:ℝ)-n-1/2) * ((j:ℝ)-n-1/2)))) ?_ ?_
    · rw [div_mul_cancel₀ _ hd,eh]
      ring
    ring

lemma stretch_diag (c j : ℕ) :
    ((c+j).choose j:ℝ) * stretch c j j = ((2*c+2*j).choose (2*j):ℝ) := by
  induction j with
  | zero => simp [stretch]
  | succ j ih =>
    rw [stretch_step, ← Nat.add_assoc c j 1, show 2*(j+1)=2*j+1+1 by omega,
      ← Nat.add_assoc (2*c) _ 1,← Nat.add_assoc (2*c) _ 1]
    have choose (a b : ℕ) : ((a+1).choose (b+1):ℝ) =
        ((a:ℝ)+1) * a.choose b / ((b:ℝ)+1) := by
      rw [eq_div_iff (by positivity)]
      exact_mod_cast (Nat.add_one_mul_choose_eq a b).symm
    rw [choose (c+j),choose (2*c+2*j+1),choose (2*c+2*j), ← ih]
    push_cast
    field_simp
    ring

theorem total_even {c : ℕ} (hc : 0 < c) (j : ℕ) :
    totalSeq c (-(c:ℝ)-j-1/2) j = ((2*c+2*j).choose (2*j):ℝ) := by
  rw [total_stretch hc j j le_rfl,stretch_diag]

end
end B26.Color.Ladder

/-!
Positive sums over harmonic levels with a separate penalty for odd levels.
The weights at even levels are the same as in the proposed sharp constant.
-/
namespace B26.Color.Ladder
open Finset
noncomputable section
variable {c j k : ℕ}

def ratioLevel (c j : ℕ) : ℕ → ℝ
  | 0 => 1
  | k+1 => ratioLevel c j k * ((eigenvalue (2*c) j - eigenvalue (2*c) (2*k)) /
      (eigenvalue (2*c) j - eigenvalue (2*c) (2*k+1)))

lemma ratioLevel_pos (c j k : ℕ) (h : 2*k ≤ j) : 0 < ratioLevel c j k := by
  induction k with
  | zero => rw [ratioLevel]; exact one_pos
  | succ k ih =>
    rw [ratioLevel]
    exact mul_pos (ih (by omega)) (div_pos
      (sub_pos.mpr (eigen_strict _ (show 2*k < j by omega)))
      (sub_pos.mpr (eigen_strict _ (show 2*k+1 < j by omega))))

lemma ratioLevel_zero (c j k : ℕ) (h : j < 2*k) : ratioLevel c j k = 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [ratioLevel]
    by_cases h' : j < 2*k
    · rw [ih h',zero_mul]
    rcases (show j=2*k ∨ j=2*k+1 by omega) with h|h
    · rw [h,sub_self,zero_div,mul_zero]
    · rw [h,sub_self,div_zero,mul_zero]

lemma ratioLevel_even (c j k : ℕ) :
    ratioLevel c (2*j) k = fracSeq c j k * fracSeq c (-(c:ℝ)-j-1/2) k := by
  induction k with
  | zero => simp [ratioLevel,fracSeq]
  | succ k ih =>
    rw [ratioLevel,ih,fracSeq,fracSeq]
    have e : (eigenvalue (2*c) (2*j)-eigenvalue (2*c) (2*k)) /
        (eigenvalue (2*c) (2*j)-eigenvalue (2*c) (2*k+1)) =
        (((j:ℝ)-k) / (j+c+k+1)) *
          ((-(c:ℝ)-j-1/2-k) / (-(c:ℝ)-j-1/2+c+k+1)) := by
      rw [div_mul_div_comm, show eigenvalue (2*c) (2*j)-eigenvalue (2*c) (2*k) =
        (-4:ℝ) * (((j:ℝ)-k)*(-(c:ℝ)-j-1/2-k)) by unfold eigenvalue; push_cast; ring,
        show eigenvalue (2*c) (2*j)-eigenvalue (2*c) (2*k+1) =
          (-4:ℝ) * (((j:ℝ)+c+k+1)*(-(c:ℝ)-j-1/2+c+k+1)) by unfold eigenvalue; push_cast; ring,
        mul_div_mul_left _ _ (by norm_num : (-4:ℝ) ≠ 0)]
    rw [e]; ring

lemma mult_pos {c : ℝ} (hc : 0 < c) (k : ℕ) : 0 < multSeq c k := by
  have h : 0 < dimSeq c k := by
    induction k with
    | zero => rw [dimSeq]; exact one_pos
    | succ k ih => rw [dimSeq]; positivity
  unfold multSeq
  positivity

def major (a c j : ℕ) : ℝ :=
  ∑ k ∈ range (a+1), multSeq c k * ratioLevel c j k

lemma major_even {a : ℕ} (hc : 0 < c) (hj : j ≤ a) :
    major a c (2*j) = ((2*c+2*j).choose (2*j):ℝ) := by
  unfold major
  refine Eq.trans (sum_subset (f:=fun k => multSeq c k * ratioLevel c (2*j) k)
    (range_mono (Nat.succ_le_succ hj)) ?_).symm ?_
  · intro k _ hk
    rw [mem_range] at hk
    rw [ratioLevel_zero c (2*j) k (by omega),mul_zero]
  simp only [ratioLevel_even]
  exact total_even hc j

def loss (a c j : ℕ) := major a c j - (-1:ℝ)^j * (2*c+j).choose j

lemma loss_nn {a : ℕ} (hc : 0 < c) (hj : j ≤ 2*a+1) : 0 ≤ loss a c j := by
  unfold loss
  rcases Nat.even_or_odd j with he|ho
  · rw [he.neg_one_pow,one_mul]
    obtain ⟨n,hn⟩ := he
    rw [show j=2*n by omega,major_even hc (by omega),sub_self]
  rw [ho.neg_one_pow,neg_one_mul,sub_neg_eq_add]
  apply add_nonneg _ (by positivity)
  refine sum_nonneg fun k _ => mul_nonneg (mult_pos (by exact_mod_cast hc : 0 < (c:ℝ)) _).le ?_
  rcases le_or_gt (2*k) j with h|h
  · exact (ratioLevel_pos c j k h).le
  rw [ratioLevel_zero c j k h]

def size (a c : ℕ) (Q : ℕ → ℝ) (k : ℕ) :=
  ∑ j ∈ range (2*a+1+1), ratioLevel c j k * Q j

def remainder (a c : ℕ) (Q : ℕ → ℝ) : ℝ :=
  ∑ j ∈ range (2*a+1+1), loss a c j * Q j

theorem weighted_expansion (a c : ℕ) (Q : ℕ → ℝ) :
    (∑ j ∈ range (2*a+1+1), (-1:ℝ)^j * (2*c+j).choose j * Q j) + remainder a c Q =
      ∑ k ∈ range (a+1), multSeq c k * size a c Q k := by
  unfold remainder size loss major
  rw [← sum_add_distrib]
  conv_rhs =>
    simp only [mul_sum]
    rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← add_mul,add_sub_cancel,sum_mul]
  simp only [mul_assoc]

def comparison (a b c : ℕ) (k : ℕ) := fracSeq c a k * fracSeq c b k

theorem weighted_yang {c : ℕ} (hc : 0 < c) (a b : ℕ) :
    ∑ k ∈ range (a+1), multSeq c k * comparison a b c k = yang a b c :=
  total_yang hc a b

end
end B26.Color.Ladder

/-! The ratios in the two weighted sums come from actual squared norms. -/
namespace B26.Color.Ladder
open Finset B26.Fock
noncomputable section

def shrink (c j : ℕ) : ℕ → ℝ
  | 0 => 1
  | k+1 => shrink c j k / (eigenvalue (2*c) j - eigenvalue (2*c) (2*k+1))

lemma ratio_sq (c j k : ℕ) :
    (shrink c j k)^2 * spectralCoeff (2*c) j (2*k) = ratioLevel c j k := by
  induction k with
  | zero => simp [shrink,spectralCoeff,ratioLevel]
  | succ k ih =>
    rw [show 2*(k+1)=2*k+1+1 by omega,shrink,spectralCoeff,spectralCoeff,ratioLevel,← ih]
    by_cases h : eigenvalue (2*c) j - eigenvalue (2*c) (2*k+1) = 0
    · simp [h]
    field_simp

variable {ι : Type} [LinearOrder ι] [Fintype ι]
variable {p q r c : ℕ} {v : ℕ → Kernel ι} {x y : State ι}

def massAt (q : ℕ) (v : ℕ → Kernel ι) (j : ℕ) := dot q (v j) (v j) / q.factorial

def filtered (q c : ℕ) (v : ℕ → Kernel ι) (k : ℕ) :=
  ∑ j ∈ range (q+1), shrink c j k • iterate (2*k) (v j)

lemma filtered_zero {f : Kernel ι} (hv : f = ∑ i ∈ range (q+1), v i) (c : ℕ) :
    filtered q c v 0 = f := by
  rw [hv]
  unfold filtered
  exact sum_congr rfl fun j _ => by
    rw [shrink,Nat.mul_zero,iterate]
    exact one_smul ℝ _

lemma moments_ortho
    (ev : ∀ i ∈ range (q+1), Maps q p (v i) ∧ Eigen q (eigenvalue r i) (v i))
    (hpq : q ≤ p) (hd : Fintype.card ι = q+p+r) {k : ℕ} (hk : k ≤ q)
    {i j : ℕ} (hi : i ∈ range (q+1)) (hj : j ∈ range (q+1)) (hne : i ≠ j) :
    dot (q-k) (iterate k (v i)) (iterate k (v j)) = 0 := by
  have h := moment_eigen (ev i hi).1 (ev i hi).2 hpq hd hk (v j)
  rw [orthogonal (ev i hi).2 (ev j hj).2 hne, mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (by positivity)

theorem filtered_norm
    (ev : ∀ i ∈ range (q+1), Maps q p (v i) ∧ Eigen q (eigenvalue (2*c) i) (v i))
    (hpq : q ≤ p) (hd : Fintype.card ι = q+p+2*c) {k : ℕ} (hk : 2*k ≤ q) :
    dot (q-2*k) (filtered q c v k) (filtered q c v k) =
      ((q-2*k).factorial:ℝ) * ∑ j ∈ range (q+1), ratioLevel c j k * massAt q v j := by
  rw [filtered,dot_sum,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [dot_scale,dot_comm,dot_sum,sum_eq_single_of_mem i hi]
  · have h := moment_eigen (ev i hi).1 (ev i hi).2 hpq hd hk (v i)
    rw [dot_scale,← ratio_sq,massAt]
    have hn : (q.factorial:ℝ) ≠ 0 := by positivity
    field_simp
    linear_combination (shrink c i k)^2 * h
  intro j hj hji
  rw [dot_scale,moments_ortho ev hpq hd hk hj hi hji,mul_zero]

lemma filtered_maps
    (ev : ∀ i ∈ range (q+1), Maps q p (v i) ∧ Eigen q (eigenvalue (2*c) i) (v i))
    (hpq : q ≤ p) (hd : Fintype.card ι = q+p+2*c) {k : ℕ} (hk : 2*k ≤ q) :
    Maps (q-2*k) (p-2*k) (filtered q c v k) := by
  intro u hu s hs
  rw [filtered,LinearMap.sum_apply,Finset.sum_apply]
  refine sum_eq_zero fun j hj => ?_
  rw [LinearMap.smul_apply,Pi.smul_apply,
    (down_eigen (ev j hj).1 (ev j hj).2 hpq hd hk).1 hu s hs,smul_zero]

lemma filtered_degree
    (ev : ∀ i ∈ range (q+1), Maps q p (v i) ∧ Eigen q (eigenvalue (2*c) i) (v i))
    (hpq : q ≤ p) (hd : Fintype.card ι = q+p+2*c) {k : ℕ} (hk : 2*k ≤ q) :
    dot (q-2*k) (filtered q c v k) (filtered q c v k) / (q-2*k).factorial =
      ∑ j ∈ range (q+1), ratioLevel c j k * massAt q v j := by
  rw [filtered_norm ev hpq hd hk,mul_div_cancel_left₀ _ (by positivity)]

end
end B26.Color.Ladder

/-! A first-order relation among the filtered kernels. -/
namespace B26.Color.Ladder
open Finset B26.Fock
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι]
variable {p q c j k : ℕ} {v : ℕ → Kernel ι} {u : State ι}

lemma up_sum (s : Finset ℕ) (t : ℕ → Kernel ι) :
    up (∑ i ∈ s, t i) = ∑ i ∈ s, up (t i) := by
  apply LinearMap.ext
  intro z
  simp only [up_apply,LinearMap.sum_apply,map_sum]
  rw [sum_comm]

def fault (q c : ℕ) (v : ℕ → Kernel ι) (k : ℕ) : Kernel ι :=
  down (filtered q c v k) - up (filtered q c v (k+1))

lemma next_mode {f : Kernel ι} (hm : Maps q p f) (he : Eigen q (eigenvalue (2*c) j) f)
    (hpq : q ≤ p) (hd : Fintype.card ι = q+p+2*c) (hk : 2*k+1 ≤ q)
    (hu : Degree (q-(2*k+1)) u) :
    down (shrink c j k • iterate (2*k) f) u -
    up (shrink c j (k+1) • iterate (2*(k+1)) f) u =
    if j=2*k+1 then shrink c j k • iterate (2*k+1) f u else 0 := by
  have e := (down_eigen hm he hpq hd hk).2 hu
  rw [down_scale,up_scale,LinearMap.smul_apply,LinearMap.smul_apply,
      show 2*(k+1)=2*k+1+1 by omega,iterate,e,shrink,smul_smul]
  by_cases h : j = 2*k+1
  · simp only [ite_true,h,sub_self,div_zero,zero_mul,zero_smul,sub_zero,iterate]
  have h0 : eigenvalue (2*c) j - eigenvalue (2*c) (2*k+1) ≠ 0 :=
    sub_ne_zero.mpr ((eigen_strict _).injective.ne h)
  rw [if_neg h,div_mul_cancel₀ _ h0,iterate,sub_self]

theorem fault_eq
    (ev : ∀ i ∈ range (q+1), Maps q p (v i) ∧ Eigen q (eigenvalue (2*c) i) (v i))
    (hpq : q ≤ p) (hd : Fintype.card ι = q+p+2*c) (hk : 2*k+1 ≤ q)
    (hu : Degree (q-(2*k+1)) u) :
    fault q c v k u = shrink c (2*k+1) k • iterate (2*k+1) (v (2*k+1)) u := by
  rw [fault,filtered,filtered,down_sum,up_sum,LinearMap.sub_apply,LinearMap.sum_apply,
    LinearMap.sum_apply,← sum_sub_distrib]
  refine Eq.trans (b:=∑ j ∈ range (q+1), if j=2*k+1 then
    shrink c j k • iterate (2*k+1) (v j) u else 0) ?_ ?_
  · exact sum_congr rfl fun j hj => next_mode (ev j hj).1 (ev j hj).2 hpq hd hk hu
  rw [sum_ite_eq',if_pos (mem_range_succ_iff.mpr hk)]

def normAt (l : ℕ) (f : Kernel ι) := dot l f f / l.factorial

theorem fault_norm
    (ev : ∀ i ∈ range (q+1), Maps q p (v i) ∧ Eigen q (eigenvalue (2*c) i) (v i))
    (hpq : q ≤ p) (hd : Fintype.card ι = q+p+2*c) (hk : 2*k+1 ≤ q) :
    normAt (q-(2*k+1)) (fault q c v k) =
      ratioLevel c (2*k+1) k * (eigenvalue (2*c) (2*k+1)-eigenvalue (2*c) (2*k)) *
        massAt q v (2*k+1) := by
  let j := 2*k+1
  have h := ev j (mem_range_succ_iff.mpr hk)
  have e (g : Kernel ι) : dot (q-j) (fault q c v k) g =
      shrink c j k * dot (q-j) (iterate j (v j)) g := by
    rw [← dot_scale]
    exact dot_congr (fun _ hu => fault_eq ev hpq hd hk hu) g
  have he := moment_eigen h.1 h.2 hpq hd hk (v j)
  rw [spectralCoeff] at he
  unfold normAt
  rw [e,dot_comm,e, ← ratio_sq,massAt]
  have h0 : (q.factorial:ℝ) ≠ 0 := by positivity
  have h1 : ((q-j).factorial:ℝ) ≠ 0 := by positivity
  change _ / ((q-j).factorial:ℝ) = _
  field_simp
  unfold j at *
  linear_combination (shrink c (2*k+1) k)^2 * he

end
end B26.Color.Ladder

/-! Exact weighted squared norms with the odd-mode loss expressed by the
differences of two neighboring contractions. -/
namespace B26.Color.Ladder
open Finset B26.Fock
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι]
variable {p a b c : ℕ} {v : ℕ → Kernel ι} {x y : State ι}

def charge (a c k : ℕ) : ℝ :=
  loss a c (2*k+1) /
    (ratioLevel c (2*k+1) k * (eigenvalue (2*c) (2*k+1)-eigenvalue (2*c) (2*k)))

lemma charge_nonneg (hc : 0 < c) {k : ℕ} (hk : k ≤ a) : 0 ≤ charge a c k := by
  exact div_nonneg (loss_nn hc (by omega)) (mul_nonneg
    (ratioLevel_pos _ _ _ (by omega)).le (sub_pos.mpr (eigen_strict _ (by omega))).le)

lemma charge_exact
    (ev : ∀ i ∈ range (2*a+1+1), Maps (2*a+1) p (v i) ∧
      Eigen (2*a+1) (eigenvalue (2*c) i) (v i))
    (hpq : 2*a+1 ≤ p) (hd : Fintype.card ι = 2*a+1+p+2*c) {k : ℕ} (hk : k ≤ a) :
    charge a c k * normAt (2*a+1-(2*k+1)) (fault (2*a+1) c v k) =
      loss a c (2*k+1) * massAt (2*a+1) v (2*k+1) := by
  rw [charge,fault_norm ev hpq hd (by omega),← mul_assoc,div_mul_cancel₀]
  exact (mul_pos (ratioLevel_pos _ _ _ (by omega))
    (sub_pos.mpr (eigen_strict _ (by omega)))).ne'

lemma even_odd_sum (n : ℕ) (g : ℕ → ℝ) :
    ∑ i ∈ range (2*n), g i = ∑ j ∈ range n, (g (2*j) + g (2*j+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega,sum_range_succ,sum_range_succ,ih,
      sum_range_succ _ n,add_assoc]

lemma remainder_exact
    (ev : ∀ i ∈ range (2*a+1+1), Maps (2*a+1) p (v i) ∧
      Eigen (2*a+1) (eigenvalue (2*c) i) (v i))
    (hpq : 2*a+1 ≤ p) (hd : Fintype.card ι = 2*a+1+p+2*c) (hc : 0 < c) :
    remainder a c (massAt (2*a+1) v) =
      ∑ k ∈ range (a+1), charge a c k * normAt (2*a+1-(2*k+1)) (fault (2*a+1) c v k) := by
  unfold remainder
  rw [show 2*a+1+1=2*(a+1) by omega,even_odd_sum]
  refine sum_congr rfl fun k hk => ?_
  have hg := mem_range_succ_iff.mp hk
  have he : loss a c (2*k) = 0 := by
    rw [loss,major_even hc hg,(even_two_mul k).neg_one_pow,one_mul,sub_self]
  rw [he,zero_mul,zero_add,charge_exact ev hpq hd hg]

lemma fixed_moments {q r : ℕ}
    (hy : Degree q y) (_hx : Degree p x) (hpq : q ≤ p)
    (hd : Fintype.card ι = q+p+r)
    (hv : mixedMap y x = ∑ i ∈ range (q+1), v i)
    (ev : ∀ i ∈ range (q+1), Maps q p (v i) ∧ Eigen q (eigenvalue r i) (v i))
    (k : ℕ) (hk : k ≤ q) :
    traceMoment q k y x = ∑ i ∈ range (q+1), pairCoeff r i k * massAt q v i := by
  have h : dot (q-k) (iterate k (mixedMap y x)) (iterate k (mixedMap y x)) =
      ((q-k).factorial:ℝ) * ∑ i ∈ range (q+1), spectralCoeff r i k * massAt q v i := by
    conv_lhs => lhs; rw [hv,iterate_sum]
    rw [dot_sum,mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have e := moment_eigen (ev i hi).1 (ev i hi).2 hpq hd hk (mixedMap y x)
    have e' : dot q (v i) (mixedMap y x) = dot q (v i) (v i) := by
      rw [hv]; exact diagonal_sum ev hi
    rw [e'] at e
    rw [massAt,← mul_assoc, ← mul_div_assoc, eq_div_iff (by positivity), mul_comm]
    exact e
  rw [iterated_dot hy x hk] at h
  simp only [spectral_binomial,mul_assoc,← mul_sum] at h
  unfold traceMoment
  rw [div_eq_iff (by positivity),mul_comm]
  apply mul_left_cancel₀ (show (k.factorial:ℝ)^2 ≠ 0 by positivity)
  rw [h,mul_left_comm]

lemma fixed_wedge {q r : ℕ}
    (hy : Degree q y) (hx : Degree p x) (hpq : q ≤ p)
    (hd : Fintype.card ι = q+p+r)
    (hv : mixedMap y x = ∑ i ∈ range (q+1), v i)
    (ev : ∀ i ∈ range (q+1), Maps q p (v i) ∧ Eigen q (eigenvalue r i) (v i)) :
    Fock.sq (wedge y x) =
      ∑ j ∈ range (q+1), (-1:ℝ)^j * (r+j).choose j * massAt q v j := by
  rw [trace_wedge hy x]
  refine Eq.trans (b:=∑ k ∈ range (q+1), ∑ i ∈ range (q+1),
    (-1:ℝ)^k * pairCoeff r i k * massAt q v i) ?_ ?_
  · refine sum_congr rfl fun k hk => ?_
    rw [fixed_moments hy hx hpq hd hv ev k (mem_range_succ_iff.mp hk),mul_sum]
    simp only [mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [← sum_mul,signed_pair r q i (mem_range_succ_iff.mp hi)]

end
end B26.Color.Ladder

/-!
Reduction to a weighted inequality on a sequence of operators. Only the
initial map is required to be the mixed map of two unit forms.
-/
namespace B26.Color.Ladder
open Finset B26.Fock
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι]
variable {p a b c : ℕ} {x y : State ι} {D : ℝ}

def sizeSum (a c : ℕ) (u : ℕ → Kernel ι) : ℝ :=
  ∑ k ∈ range (a+1), multSeq c k * normAt (2*a+1-2*k) (u k)

def lossSum (a c : ℕ) (u : ℕ → Kernel ι) : ℝ :=
  ∑ k ∈ range (a+1), charge a c k *
    normAt (2*a+1-(2*k+1)) (down (u k) - up (u (k+1)))

end
end B26.Color.Ladder

/-!
Reduction to a weighted inequality on a sequence of operators. Only the
initial map is required to be the mixed map of two unit forms.
-/
namespace B26.Color.Ladder
open Finset B26.Fock
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι]
variable {p a b c : ℕ} {x y : State ι} {D : ℝ}

lemma fault_eigen {q : ℕ} {v : ℕ → Kernel ι}
    (ev : ∀ i ∈ range (q+1), Maps q p (v i) ∧ Eigen q (eigenvalue (2*c) i) (v i))
    (hpq : q ≤ p) (hd : Fintype.card ι = q+p+2*c) {k : ℕ} (hk : 2*k+1 ≤ q) :
    Eigen (q-(2*k+1)) 0 (fault q c v k) := by
  have e := ev (2*k+1) (mem_range_succ_iff.mpr hk)
  have h := (down_eigen e.1 e.2 hpq hd hk).2
  rw [sub_self] at h
  intro w hw
  rw [zero_smul]
  let f := iterate (2*k+1) (v (2*k+1))
  have hx : up (down (fault q c v k)) w =
      shrink c (2*k+1) k • up (down f) w := by
    by_cases hz : q-(2*k+1)=0
    · rw [hz] at hw
      simp [up_apply,vac_drop hw]
    have ht : q-(2*k+1)=(q-(2*k+1)-1)+1 := by omega
    rw [up_apply,up_apply,smul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [down_apply,down_apply,map_sum,map_sum,smul_sum]
    refine sum_congr rfl fun j _ => ?_
    have hm : Degree (q-(2*k+1)) (Ladder.c j (Ladder.a i w)) := by
      rw [ht] at hw ⊢
      exact cre_deg (ann_deg hw i) j
    rw [fault_eq ev hpq hd hk hm,map_smul,map_smul]
  rw [hx,show up (down f) w = 0 by simpa using h hw,smul_zero]

theorem harmonic_identity (hy : Degree (2*a+1) y) (hx : Degree p x)
    (hpq : 2*a+1 ≤ p) (hd : Fintype.card ι = 2*a+1+p+2*c) (hc : 0 < c) :
    ∃ u : ℕ → Kernel ι, u 0 = mixedMap y x ∧ u (a+1) = 0 ∧
      (∀ k ≤ a, Maps (2*a+1-2*k) (p-2*k) (u k)) ∧
      (∀ k < a, Eigen (2*a+1-(2*k+1)) 0 (down (u k) - up (u (k+1)))) ∧
      Fock.sq (wedge y x) + lossSum a c u = sizeSum a c u := by
  obtain ⟨v,hv,ev⟩ := modes (mixed_degree hy hx) hpq hd
  let u (k : ℕ) : Kernel ι := if k ≤ a then filtered (2*a+1) c v k else 0
  have hu (k : ℕ) (hk : k ≤ a) : u k = filtered (2*a+1) c v k := if_pos hk
  refine ⟨u,(hu 0 (by omega)).trans (filtered_zero hv c), if_neg (by omega), ?_, ?_, ?_⟩
  · intro k hk
    rw [hu k hk]
    exact filtered_maps ev hpq hd (by omega)
  · intro k hk
    rw [hu k hk.le, hu (k+1) hk]
    exact fault_eigen ev hpq hd (by omega)
  have hl : lossSum a c u = remainder a c (massAt (2*a+1) v) := by
    rw [remainder_exact ev hpq hd hc,lossSum]
    refine sum_congr rfl fun k hk => ?_
    have ht := mem_range_succ_iff.mp hk
    rw [hu k ht]
    rcases ht.eq_or_lt with h|h
    · subst k
      rw [Nat.sub_self]
      have e (f g : Kernel ι) : normAt 0 (down f - up g) =
          normAt 0 (down f) := by
        simp [normAt,dot,up_apply,vac_drop vac_deg]
      rw [fault,e,e]
    rw [hu (k+1) h]
    rfl
  rw [fixed_wedge hy hx hpq hd hv ev,hl,weighted_expansion,sizeSum]
  refine sum_congr rfl fun k hk => ?_
  have ht := mem_range_succ_iff.mp hk
  rw [hu k ht,normAt,filtered_degree ev hpq hd (by omega)]
  rfl

theorem worst_chain (h : Worst (2*b+1) (2*a+1) (2*c) x y D)
    (hab : a ≤ b) (hc : 0 < c) :
    ∃ u : ℕ → Kernel ι, u 0 = mixedMap y x ∧ u (a+1) = 0 ∧
      (∀ k ≤ a, Maps (2*a+1-2*k) (2*b+1-2*k) (u k)) ∧
      (∀ k < a, Eigen (2*a+1-(2*k+1)) 0 (down (u k) - up (u (k+1)))) ∧
      yang a b c + lossSum a c u < sizeSum a c u := by
  obtain ⟨u,h0,h1,hu,hv,he⟩ := harmonic_identity h.dy h.dx (by omega) h.flip.dim hc
  refine ⟨u,h0,h1,hu,hv,?_⟩
  rw [← he,h.flip.sharp,factor,show (2*a+1)/2=a by omega,
    show (2*b+1)/2=b by omega, show (2*c)/2=c by omega]
  exact add_lt_add_left (lt_mul_of_one_lt_left (yang_pos ..) h.large) _

end
end B26.Color.Ladder
