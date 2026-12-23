import PairedMax
import Extend
import Entropy
import Ordering
import Locked
import Mathlib.Data.Fintype.WithTopBot

/-!
Bounds for every cut in every dimension. For even `K` the largest eigenvalue of the
`K`-particle matrix is at most `(e N / K)^(K/2)`. If `N` and the number of orbitals are also
even, it is at most `e √(K/2)` times Yang's value. An odd cut is reduced to smaller even
cuts by the anticommutator. These bounds are not sharp.
-/
namespace B26.Fock
open Finset
noncomputable section
variable {ι : Type*} [LinearOrder ι] [Fintype ι]

omit [LinearOrder ι] [Fintype ι] in
lemma grade_degree {p : ℕ} {x : State ι} (hx : Degree p x) (a : ℂ) :
    grade (fun n => a^n) x = a^p • x := by
  funext s
  by_cases h : s.card = p
  · simp [grade,h]
  · simp [grade,hx s h]

/-- Weighted bound for the exterior product at fixed degrees. -/
theorem weighted_bound {m : ℕ} (hd : Fintype.card ι = 2*m) {a b c : ℝ}
    (hs : SiteBound (a^2) (b^2) (c^2)) {p q r : ℕ} (h : p+q+r = 2*m) {B : ℝ} (hB : 0 ≤ B)
    (hw : 1 ≤ (a^p*b^q*c^r)^2 * B) : Bound ι p q B := by
  obtain ⟨U⟩ := exists_upDown hd
  apply bound_of_unit
  intro x y hx hy hx1 hy1
  set w := wedge x y with hwdef
  rcases (sq_nn w).eq_or_lt with h0|h0
  · rw [← h0]; exact hB
  have hwd : Degree (p+q) w := wedge_deg hx hy
  have hzd : Degree r (holes w) := holes_degree (by omega) hwd
  set t := √(sq w) with ht
  have htp : 0 < t := Real.sqrt_pos.mpr h0
  have ht2 : t^2 = sq w := Real.sq_sqrt h0.le
  let z : State ι := t⁻¹ • holes w
  have hz : Degree r z := fun s hs => by simp [z,hzd s hs]
  have hz1 : sq z = 1 := by
    rw [sq_scale,holes_sq,← ht2]; field_simp
  have key := U.pairing_le hs (by omega : (p+q+r) % 2 = 0) hx.parity hy.parity hz.parity
    hx1 hy1 hz1
  have e1 : pairing a b c x y z = (((a^p*b^q*c^r*t⁻¹ : ℝ)) : ℂ) * wedge w (holes w) univ := by
    rw [pairing,grade_degree hx,grade_degree hy,grade_degree hz,top]
    have : z = ((t⁻¹ : ℝ) : ℂ) • holes w := (Complex.coe_smul _ _).symm
    rw [this]
    simp only [wedge_cl,wedge_cr]
    rw [← wedge_assoc hx,← hwdef]
    simp only [Pi.smul_apply,smul_eq_mul]
    push_cast; ring
  have e2 : (wedge w (holes w) univ).re = sq w := volume_right w w
  have e3 : |a^p*b^q*c^r| * t⁻¹ * sq w ≤ 1 := by
    have h1 : ‖pairing a b c x y z‖ = |a^p*b^q*c^r| * t⁻¹ * ‖wedge w (holes w) univ‖ := by
      rw [e1,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos (inv_pos.mpr htp)]
    rw [h1] at key
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) key
    rw [← e2]
    exact (le_abs_self _).trans (Complex.abs_re_le_norm _)
  have e4 : |a^p*b^q*c^r| * t ≤ 1 := by
    refine le_trans (le_of_eq ?_) e3
    rw [← ht2]; field_simp
  have e5 : (a^p*b^q*c^r)^2 * sq w ≤ 1 := by
    rw [← ht2,← sq_abs,← mul_pow]
    exact pow_le_one₀ (by positivity) e4
  calc sq w = sq w * 1 := (mul_one _).symm
    _ ≤ sq w * ((a^p*b^q*c^r)^2 * B) := mul_le_mul_of_nonneg_left hw h0.le
    _ = (a^p*b^q*c^r)^2 * sq w * B := by ring
    _ ≤ 1 * B := mul_le_mul_of_nonneg_right e5 hB
    _ = B := one_mul B

/-- More particles than orbitals: nothing to prove. -/
lemma bound_large {p q : ℕ} {B : ℝ} (hB : 0 ≤ B) (h : Fintype.card ι < p+q) : Bound ι p q B := by
  intro x y hx hy
  have : wedge x y = 0 := by
    funext s
    exact wedge_deg hx hy s (by have := card_le_univ s; omega)
  rw [this,(sq_zero_iff _).mpr rfl]
  exact mul_nonneg (mul_nonneg hB (sq_nn _)) (sq_nn _)

/-- The value of the even bound. For `k = 0` it equals one. -/
def growth (q k : ℕ) : ℝ := (Real.exp 1 * ((2*k+q : ℕ) : ℝ) / ((2*k : ℕ) : ℝ))^k

lemma growth_nn (q k : ℕ) : 0 ≤ growth q k := by unfold growth; positivity

lemma growth_weight {k : ℕ} (hk : 1 ≤ k) (q : ℕ) :
    1 ≤ ((√√(((2*k:ℕ):ℝ)/((2*k+q:ℕ):ℝ)))^(2*k) * (√√((q:ℝ)/((2*k+q:ℕ):ℝ)))^q)^2 *
      growth q k := by
  have hk' : (0:ℝ) < ((2*k:ℕ):ℝ) := by exact_mod_cast (by omega : 0 < 2*k)
  have hN : (0:ℝ) < ((2*k+q:ℕ):ℝ) := by exact_mod_cast (by omega : 0 < 2*k+q)
  set θ := ((2*k:ℕ):ℝ)/((2*k+q:ℕ):ℝ) with hθ
  set η := (q:ℝ)/((2*k+q:ℕ):ℝ) with hη
  have h0 : 0 < θ := div_pos hk' hN
  have h1 : 0 ≤ η := by positivity
  have fourth {t : ℝ} (ht : 0 ≤ t) : √√t^4 = t := by
    rw [show 4 = 2*2 by rfl,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt ht]
  have hg : growth q k = Real.exp 1^k * (θ⁻¹)^k := by
    rw [growth,← mul_pow,hθ,inv_div,mul_div_assoc]
  have hη2 : 1 ≤ Real.exp 1^k * √η^q := by
    have h2 : 1 ≤ (Real.exp 1^k * √η^q)^2 := by
      have e : (Real.exp 1^k * √η^q)^2 = Real.exp 1^(2*k) * η^q := by
        rw [mul_pow,← pow_mul,← pow_mul,mul_comm k 2,mul_comm q 2,pow_mul (√η),Real.sq_sqrt h1]
      rw [e]
      rcases Nat.eq_zero_or_pos q with hq|hq
      · subst hq
        rw [pow_zero,mul_one]
        exact one_le_pow₀ (by linarith [Real.add_one_le_exp (1:ℝ)])
      have hq' : (0:ℝ) < q := by exact_mod_cast hq
      have h3 : η⁻¹ ≤ Real.exp (((2*k:ℕ):ℝ)/q) := by
        have := Real.add_one_le_exp (((2*k:ℕ):ℝ)/q)
        refine le_trans (le_of_eq ?_) this
        rw [hη,inv_div]
        push_cast
        field_simp
      have h4 := pow_le_pow_left₀ (inv_nonneg.mpr h1) h3 q
      have hη' : 0 < η := div_pos hq' hN
      rw [← Real.exp_nat_mul,mul_div_cancel₀ _ hq'.ne',inv_pow] at h4
      have h5 : Real.exp ((2*k:ℕ):ℝ) = Real.exp 1^(2*k) := by
        rw [← Real.exp_nat_mul,mul_one]
      rw [h5] at h4
      have h6 := mul_le_mul_of_nonneg_right h4 (pow_pos hη' q).le
      rwa [inv_mul_cancel₀ (pow_pos hη' q).ne'] at h6
    have h3 : 0 ≤ Real.exp 1^k * √η^q := by positivity
    nlinarith
  have e : ((√√θ)^(2*k) * (√√η)^q)^2 * growth q k = Real.exp 1^k * √η^q := by
    rw [hg,mul_pow,← pow_mul,← pow_mul,show 2*k*2 = 4*k by ring,pow_mul,fourth h0.le,
      mul_comm q 2,pow_mul (√√η),Real.sq_sqrt (Real.sqrt_nonneg _),inv_pow]
    have := pow_pos h0 k
    field_simp
  rw [e]
  exact hη2

/-- Even cut, in an even number of orbitals. -/
lemma even_cut_aux {m : ℕ} (hd : Fintype.card ι = 2*m) {k : ℕ} (hk : 1 ≤ k) (q : ℕ) :
    Bound ι (2*k) q (growth q k) := by
  rcases Nat.lt_or_ge (Fintype.card ι) (2*k+q) with h|h
  · exact bound_large (growth_nn q k) h
  have hN : (0:ℝ) < ((2*k+q:ℕ):ℝ) := by exact_mod_cast (by omega : 0 < 2*k+q)
  apply weighted_bound hd (a := √√(((2*k:ℕ):ℝ)/((2*k+q:ℕ):ℝ))) (b := √√((q:ℝ)/((2*k+q:ℕ):ℝ)))
    (c := 1) (r := 2*m-(2*k+q)) ?_ (by omega) (growth_nn q k)
  · rw [one_pow,mul_one]; exact growth_weight hk q
  · rw [one_pow]
    apply site_limit
    rw [Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),← add_div]
    push_cast
    push_cast at hN
    exact div_self hN.ne'

/-- **Even cuts, every dimension and every particle number.** -/
theorem even_cut (k q : ℕ) : Bound ι (2*k) q (growth q k) := by
  rcases Nat.eq_zero_or_pos k with rfl|hk
  · simpa [growth] using empty_bound (ι := ι) q
  rcases Nat.even_or_odd' (Fintype.card ι) with ⟨m,h|h⟩
  · exact even_cut_aux h hk q
  · have h' : Fintype.card (WithTop ι) = 2*(m+1) := by
      have : Fintype.card (WithTop ι) = Fintype.card ι + 1 := Fintype.card_option
      omega
    exact (even_cut_aux h' hk q).restrict WithTop.coeOrderHom

lemma density_large {p N : ℕ} {B : ℝ} (hB : 0 ≤ B) (h : N < p) : DensityBound ι N p B := by
  intro x z hx hz
  have : residual x z = 0 := by
    funext b
    refine sum_eq_zero fun s _ => ?_
    split
    next hb =>
      by_cases e : s.card = N
      · have := card_le_card (sdiff_subset : s \ b ⊆ s)
        rw [hx _ (by omega)]; simp
      · rw [hz _ e,mul_zero]
    next => rfl
  rw [rayleigh,this,(sq_zero_iff _).mpr rfl]
  exact mul_nonneg (mul_nonneg hB (sq_nn _)) (sq_nn _)

/-- **Every even `K = 2k`, every `N`, every number of orbitals:** `λ_K ≤ (e N / K)^(K/2)`. -/
theorem even_density (N k : ℕ) :
    DensityBound ι N (2*k) ((Real.exp 1 * (N:ℝ) / ((2*k:ℕ):ℝ))^k) := by
  rcases Nat.lt_or_ge N (2*k) with h|h
  · exact density_large (by positivity) h
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le h
  exact (density_iff (growth_nn q k)).mpr (even_cut k q)

/-- **Even `K`, `N` and `M`:** Yang's value is right up to a factor depending only on `K`. -/
theorem even_yang {m n k : ℕ} (hd : Fintype.card ι = 2*m) (hn : n ≤ m) (hk : k ≤ n) :
    DensityBound ι (2*n) (2*k) (Entropy.loss k * catalogue m n (2*k)) := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hn
  have hy : catalogue (k+b+c) (k+b) (2*k) = yang k b c := by
    rw [← yang_catalogue (by omega) (by omega)]
    congr 1 <;> omega
  have hl : 0 ≤ Entropy.loss k := by
    unfold Entropy.loss; have := fac_pos k; positivity
  have h0 : 0 ≤ Entropy.loss k * yang k b c := mul_nonneg hl (yang_pos ..).le
  rw [hy,show 2*(k+b) = 2*k+2*b by ring]
  apply (density_iff h0).mpr
  have hsq (x y z : ℝ) : √(pairWeight x y z)^2 = pairWeight x y z :=
    Real.sq_sqrt (by unfold pairWeight; positivity)
  apply weighted_bound hd (a := √(pairWeight k b c)) (b := √(pairWeight b k c))
    (c := √(pairWeight c k b)) (r := 2*c) ?_ (by ring) h0
  · have hp (x y z : ℕ) : (√(pairWeight x y z)^(2*x))^2 =
        (((x+y+z:ℕ):ℝ)*x/((x+y:ℕ)*(x+z:ℕ)))^x := by
      rw [pow_mul,hsq,← pow_mul,mul_comm x 2,pow_mul]
      congr 1
      unfold pairWeight
      rw [mul_pow,div_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
      push_cast; ring
    have key := Entropy.one_le_product k b c
    have e : (√(pairWeight k b c)^(2*k) * √(pairWeight b k c)^(2*b) *
        √(pairWeight c k b)^(2*c))^2 = Entropy.product k b c := by
      rw [mul_pow,mul_pow,hp,hp,hp,Entropy.product,show b+k+c = k+b+c by omega,
        show c+k+b = k+b+c by omega,Nat.add_comm b k,Nat.add_comm c k,Nat.add_comm c b]
    rw [e]; exact key
  · rw [hsq,hsq,hsq]
    exact site_weights (by positivity) (by positivity) (by positivity)

/-- The same with a simple constant. -/
theorem even_yang_sqrt {m n k : ℕ} (hd : Fintype.card ι = 2*m) (hn : n ≤ m) (h1 : 1 ≤ k)
    (hk : k ≤ n) :
    DensityBound ι (2*n) (2*k) (Real.exp 1 * √k * catalogue m n (2*k)) := by
  intro x z hx hz
  refine (even_yang hd hn hk x z hx hz).trans ?_
  have hc : 0 ≤ catalogue m n (2*k) := by
    rw [← yang_catalogue hn (by omega)]; exact (yang_pos ..).le
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Entropy.loss_le h1) hc) (sq_nn x)) (sq_nn z)

/-- Unit forms of any even degrees, possibly mixed: `|∫ x∧y∧z|² ≤ (4/3)^m` in `2m` orbitals. -/
theorem even_mixed {m : ℕ} (hd : Fintype.card ι = 2*m) {x y z : State ι} (hx : Parity 0 x)
    (hy : Parity 0 y) (hz : Parity 0 z) (hx1 : sq x = 1) (hy1 : sq y = 1) (hz1 : sq z = 1) :
    ‖top x y z‖^2 ≤ (4/3)^m := by
  obtain ⟨U⟩ := exists_upDown hd
  set t := √(pairWeight 1 1 1) with ht
  have ht2 : t^2 = pairWeight 1 1 1 := Real.sq_sqrt (by unfold pairWeight; positivity)
  have ht4 : (t^2)^2 = 3/4 := by
    rw [ht2,pairWeight,mul_pow,div_pow,mul_pow,Real.sq_sqrt (by norm_num),
      Real.sq_sqrt (by norm_num),Real.sq_sqrt (by norm_num)]
    norm_num
  have key := U.pairing_le (a := t) (b := t) (c := t) (by
    rw [ht2]; exact site_weights zero_le_one zero_le_one zero_le_one) (by norm_num)
    hx hy hz hx1 hy1 hz1
  have e : pairing t t t x y z = ((t^(2*m) : ℝ) : ℂ) * top x y z := by
    rw [pairing,top_sum,top_sum,mul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun r _ => ?_
    split
    next h =>
      have hc : 2*m = s.card + r.card + (s ∪ r)ᶜ.card := by
        have := card_union_of_disjoint h
        have := card_compl (s ∪ r)
        have := card_le_univ (s ∪ r)
        omega
      rw [hc]
      simp only [grade]
      push_cast
      rw [pow_add,pow_add]
      ring
    next h => rw [mul_zero]
  rw [e,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)] at key
  have h2 := pow_le_one₀ (n := 2) (by positivity) key
  rw [mul_pow,pow_mul,← pow_mul,mul_comm m 2,pow_mul,ht4] at h2
  have h3 : (0:ℝ) < (3/4)^m := by positivity
  have h4 : (4/3:ℝ)^m * (3/4)^m = 1 := by rw [← mul_pow]; norm_num
  apply le_of_mul_le_mul_left _ h3
  linarith

end
end B26.Fock

/-! ## Odd cuts -/
namespace B26.Color
open Finset B26.Fock
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι]

/-- The even bound in its contracted form. -/
lemma cut_bound {j q : ℕ} {v x : State ι} (hv : Degree (2*j) v) (hx : Degree q x) :
    Fock.sq (rightCut v x) ≤ (Real.exp 1 * (q:ℝ) / ((2*j:ℕ):ℝ))^j * Fock.sq v * Fock.sq x := by
  have hB : 0 ≤ (Real.exp 1 * (q:ℝ) / ((2*j:ℕ):ℝ))^j := by positivity
  rcases Nat.lt_or_ge q (2*j) with h|h
  · have : rightCut v x = 0 := by
      funext b
      refine sum_eq_zero fun a _ => ?_
      by_cases e : a.card = 2*j
      · rw [cut_card hx (by omega),mul_zero]
      · rw [hv a e]; simp
    rw [this,(sq_zero_iff _).mpr rfl]
    exact mul_nonneg (mul_nonneg hB (sq_nn _)) (sq_nn _)
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  set w := rightCut v x with hw
  have hwd : Degree r w := rightCut_degree hv hx
  have h1 := even_cut j r v w hv hwd
  have h2 := ip_sq (wedge v w) x
  have h3 : ip (wedge v w) x = Fock.sq w := by rw [← cut_adjoint]; rfl
  rw [h3] at h2
  rcases (sq_nn w).eq_or_lt with h0|h0
  · rw [← h0]; exact mul_nonneg (mul_nonneg hB (sq_nn _)) (sq_nn _)
  apply le_of_mul_le_mul_right _ h0
  rw [← pow_two]
  refine h2.trans ((mul_le_mul_of_nonneg_right h1 (sq_nn x)).trans (le_of_eq ?_))
  unfold growth; ring

lemma ordered_le {p l : ℕ} (hl : l ≤ p) {u : State ι} (hu : Degree p u) (x : State ι) {B : ℝ}
    (h : ∀ v : State ι, Degree (p-l) v → Fock.sq (rightCut v x) ≤ B * Fock.sq v) :
    ordered l u u x x ≤ B * (p.descFactorial l : ℝ) * Fock.sq u := by
  induction l generalizing p u with
  | zero => rw [ordered_diag]; simpa using h u hu
  | succ l ih =>
    obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show p ≠ 0 by omega)
    rw [ordered]
    refine (sum_le_sum fun i _ => ih (by omega : l ≤ p) (ann_deg hu i)
      (fun v hv => h v (by rwa [Nat.succ_sub_succ]))).trans (le_of_eq ?_)
    rw [← mul_sum,ann_trace hu,Nat.succ_descFactorial_succ]
    push_cast; ring

lemma sum_even {n : ℕ} (f : ℕ → ℝ) (h : ∀ j, f (2*j+1) = 0) :
    ∑ i ∈ range (2*n), f i = ∑ j ∈ range n, f (2*j) := by
  induction n with
  | zero => simp
  | succ n ih => rw [show 2*(n+1) = 2*n+1+1 by ring,sum_range_succ,sum_range_succ,ih,h,
      sum_range_succ,add_zero]

/-- The value of the odd bound, in terms of the number of remaining particles. -/
def oddGrowth (q a : ℕ) : ℝ :=
  ∑ j ∈ range (a+1), ((2*a+1).choose (2*j) : ℝ) * (Real.exp 1 * (q:ℝ) / ((2*j:ℕ):ℝ))^j

/-- **Odd cuts, every dimension and every particle number.** -/
theorem odd_cut (a q : ℕ) : Bound ι (2*a+1) q (oddGrowth q a) := by
  intro u x hu hx
  let g : ℕ → ℝ := fun i => if i % 2 = 0 then
    ((2*a+1).choose i : ℝ) * (Real.exp 1 * (q:ℝ) / (i:ℝ))^(i/2) * Fock.sq u * Fock.sq x else 0
  have term (l : ℕ) (hl : l ∈ range (2*a+1+1)) :
      ((-1:ℝ)^(2*a+1-l) / (l.factorial:ℝ)) * ordered l u u x x ≤ g (2*a+1-l) := by
    have hl' : l ≤ 2*a+1 := Nat.le_of_lt_succ (mem_range.mp hl)
    have hf : (0:ℝ) < (l.factorial:ℝ) := by exact_mod_cast l.factorial_pos
    by_cases e : (2*a+1-l) % 2 = 0
    · obtain ⟨j,hj⟩ : ∃ j, 2*a+1-l = 2*j := ⟨(2*a+1-l)/2,by omega⟩
      have h1 := ordered_le hl' hu x
        (B := (Real.exp 1 * (q:ℝ) / ((2*j:ℕ):ℝ))^j * Fock.sq x) (fun v hv => by
          rw [hj] at hv
          exact (cut_bound hv hx).trans_eq (by ring))
      simp only [g]
      rw [if_pos e,(Nat.even_iff.mpr e).neg_one_pow,hj,show 2*j/2 = j by omega]
      have h2 : (((2*a+1).descFactorial l : ℕ) : ℝ) =
          (l.factorial:ℝ) * ((2*a+1).choose (2*j) : ℝ) := by
        rw [← hj,Nat.choose_symm hl',Nat.descFactorial_eq_factorial_mul_choose]
        push_cast; rfl
      rw [h2] at h1
      have h3 := mul_le_mul_of_nonneg_left h1 (one_div_pos.mpr hf).le
      refine h3.trans (le_of_eq ?_)
      field_simp
    · simp only [g]
      rw [if_neg e,(Nat.odd_iff.mpr (by omega)).neg_one_pow]
      exact mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg (by norm_num) hf.le) (ordered_nn l u x)
  rw [alternating_all hu]
  refine (sum_le_sum term).trans (le_of_eq ?_)
  have h1 := sum_range_reflect g (2*a+1+1)
  have h2 : ∑ l ∈ range (2*a+1+1), g (2*a+1-l) = ∑ i ∈ range (2*a+1+1), g i := by
    rw [← h1]
    exact sum_congr rfl fun l _ => by congr 1
  rw [h2,show 2*a+1+1 = 2*(a+1) by ring,sum_even g (fun j => if_neg (by omega)),oddGrowth,
    sum_mul,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  simp only [g]
  rw [if_pos (by omega),show 2*j/2 = j by omega]

/-- **Every odd `K = 2a+1`, every `N`, every number of orbitals.** -/
theorem odd_density (N a : ℕ) :
    DensityBound ι N (2*a+1) (oddGrowth (N-(2*a+1)) a) := by
  have h0 (q : ℕ) : 0 ≤ oddGrowth q a := sum_nonneg fun _ _ => by positivity
  rcases Nat.lt_or_ge N (2*a+1) with h|h
  · exact density_large (h0 _) h
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  exact (density_iff (h0 q)).mpr (odd_cut a q)

end
end B26.Color
