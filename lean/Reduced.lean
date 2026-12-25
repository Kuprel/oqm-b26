import SlaterWitness
import ThreeSharp
import TwelveParticles
import TwentyTwoAll
import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# The reduced density matrix

The other files bound the number `rayleigh x z`. Here it becomes the quadratic form of a matrix.
A state of `N` fermions is a positive matrix of trace one on the determinants with `N` orbitals.
Its `K`-particle reduction has the entries `tr (a_B† a_A ρ)`, where `a_A` removes the orbitals in `A`,
and trace `N.choose K`. A bound on `rayleigh` bounds every eigenvalue of the reduction of every
state, mixed or pure, and a pair `x`, `z` that attains the bound gives a pure state whose reduction
has that eigenvalue.
-/

open Finset Matrix
open scoped ComplexConjugate ComplexOrder
noncomputable section
namespace B26.Fock
variable {ι : Type} [LinearOrder ι] [Fintype ι]

/-- The sets of `K` orbitals. They label the determinants of `K` particles. -/
abbrev Occupied (ι : Type) (K : ℕ) := {A : Finset ι // A.card = K}

/-- The determinant with occupied set `A`. -/
def det (A : Finset ι) : State ι := fun s => if s = A then 1 else 0

/-- The amplitude of `b` after the orbitals in `A` are removed from `z`. -/
def remove (A : Finset ι) (z : State ι) (b : Finset ι) : ℂ := residual (det A) z b

/-- The `K`-particle reduced density matrix of the state `ρ`, with entries `tr (a_B† a_A ρ)`. -/
def reduced {N : ℕ} (K : ℕ) (ρ : Matrix (Occupied ι N) (Occupied ι N) ℂ) :
    Matrix (Occupied ι K) (Occupied ι K) ℂ :=
  of fun A B => ∑ b, ∑ s, ∑ t, remove A.1 (det s.1) b * ρ s t * conj (remove B.1 (det t.1) b)

/-- The amplitudes of an `N`-particle vector as a form. -/
def form {N : ℕ} (v : Occupied ι N → ℂ) : State ι := fun s => if h : s.card = N then v ⟨s,h⟩ else 0

omit [LinearOrder ι] [Fintype ι] in
theorem form_degree {N : ℕ} (v : Occupied ι N → ℂ) : Degree N (form v) := by
  intro s hs; simp [form, hs]

omit [LinearOrder ι] [Fintype ι] in
theorem form_of_degree {N : ℕ} {z : State ι} (hz : Degree N z) :
    form (fun s : Occupied ι N => z s.1) = z := by
  funext s
  by_cases h : s.card = N
  · simp [form, h]
  · simp [form, h, hz s h]

theorem form_sum {N : ℕ} (v : Occupied ι N → ℂ) (s : Finset ι) :
    form v s = ∑ A : Occupied ι N, v A * det A.1 s := by
  by_cases h : s.card = N
  · rw [Finset.sum_eq_single (⟨s,h⟩ : Occupied ι N)]
    · simp [form, h, det]
    · intro A _ hA
      have hne : s ≠ A.1 := fun e => hA (Subtype.ext e.symm)
      simp [det, hne]
    · intro hn; exact absurd (Finset.mem_univ _) hn
  · rw [Finset.sum_eq_zero]
    · simp [form, h]
    · intro A _
      have hne : s ≠ A.1 := fun e => h (e ▸ A.2)
      simp [det, hne]

omit [LinearOrder ι] in
theorem form_sq {N : ℕ} (v : Occupied ι N → ℂ) : sq (form v) = ∑ A : Occupied ι N, ‖v A‖^2 := by
  rw [sq_eq]
  have h0 : ∑ s, ‖form v s‖^2 = ∑ s ∈ univ.filter (fun s : Finset ι => s.card = N), ‖form v s‖^2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h : s.card = N
    · rw [if_pos h]
    · rw [if_neg h]; simp [form, h]
  rw [h0, Finset.sum_subtype (univ.filter fun s : Finset ι => s.card = N) (p := fun s => s.card = N)
    (by simp) (fun s => ‖form v s‖^2)]
  refine Finset.sum_congr rfl fun A _ => ?_
  simp [form, A.2]

omit [LinearOrder ι] in
theorem form_pos {N : ℕ} {v : Occupied ι N → ℂ} (hv : v ≠ 0) : 0 < sq (form v) := by
  rw [form_sq]
  obtain ⟨A,hA⟩ := Function.ne_iff.mp hv
  have hA' : v A ≠ 0 := hA
  exact Finset.sum_pos' (fun _ _ => by positivity) ⟨A, Finset.mem_univ _, by positivity⟩

/-- Removing orbitals is linear in the state. -/
theorem remove_form {N : ℕ} (A b : Finset ι) (z : Occupied ι N → ℂ) :
    remove A (form z) b = ∑ s : Occupied ι N, remove A (det s.1) b * z s := by
  simp only [remove, residual, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : b ⊆ s
  · simp only [if_pos h]
    rw [form_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun A _ => by ring
  · simp [h]

/-- `residual x z` removes the superposition `x` of determinants. -/
theorem residual_form {K : ℕ} (v : Occupied ι K → ℂ) (z : State ι) (b : Finset ι) :
    residual (form v) z b = ∑ A : Occupied ι K, conj (v A) * remove A.1 z b := by
  unfold remove residual
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : b ⊆ s
  · simp only [if_pos h]
    rw [form_sum, Finset.mul_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun A _ => ?_
    simp only [map_mul]; ring
  · simp [h]

/-- The reduction of a sum of pure states `|z j⟩⟨z j|`. -/
theorem reduced_pure {N K : ℕ} {J : Type} [Fintype J] (z : J → Occupied ι N → ℂ)
    (A B : Occupied ι K) :
    reduced K (∑ j, vecMulVec (z j) (star (z j))) A B =
      ∑ j, ∑ b, remove A.1 (form (z j)) b * conj (remove B.1 (form (z j)) b) := by
  have h (j : J) (b : Finset ι) :
      remove A.1 (form (z j)) b * conj (remove B.1 (form (z j)) b) =
        ∑ s, ∑ t, remove A.1 (det s.1) b * (z j s * conj (z j t)) * conj (remove B.1 (det t.1) b) := by
    rw [remove_form, remove_form, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    rw [map_mul]; ring
  simp only [reduced, of_apply, h]
  rw [Finset.sum_comm (s := (univ : Finset J))]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm (s := (univ : Finset J))]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm (s := (univ : Finset J))]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Matrix.sum_apply, Finset.mul_sum, Finset.sum_mul]
  rfl

private theorem sq_cast (c : ℂ) : ((‖c‖^2 : ℝ) : ℂ) = c * conj c := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- `rayleigh` is the quadratic form of the reduced density matrix. -/
theorem quadratic_form {N K : ℕ} {J : Type} [Fintype J] (z : J → Occupied ι N → ℂ)
    (v : Occupied ι K → ℂ) :
    star v ⬝ᵥ (reduced K (∑ j, vecMulVec (z j) (star (z j))) *ᵥ v) =
      ((∑ j, rayleigh (form v) (form (z j)) : ℝ) : ℂ) := by
  have h1 (j : J) : ((rayleigh (form v) (form (z j)) : ℝ) : ℂ) =
      ∑ A : Occupied ι K, ∑ B : Occupied ι K, conj (v A) *
        (∑ b, remove A.1 (form (z j)) b * conj (remove B.1 (form (z j)) b)) * v B := by
    rw [rayleigh, sq_eq, Complex.ofReal_sum]
    simp only [sq_cast, residual_form, map_sum, map_mul, Finset.sum_mul_sum, starRingEnd_self_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [Complex.ofReal_sum, Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_comm]
  simp only [dotProduct, mulVec, Pi.star_apply, RCLike.star_def]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [reduced_pure, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

omit [LinearOrder ι] in
theorem trace_pure {N : ℕ} {J : Type} [Fintype J] (z : J → Occupied ι N → ℂ) :
    (∑ j, vecMulVec (z j) (star (z j))).trace = ((∑ j, sq (form (z j)) : ℝ) : ℂ) := by
  rw [Matrix.trace_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [form_sq, Complex.ofReal_sum, trace_vecMulVec, dotProduct]
  exact Finset.sum_congr rfl fun s _ => (sq_cast _).symm

omit [LinearOrder ι] in
private theorem dot_self {K : ℕ} (v : Occupied ι K → ℂ) : star v ⬝ᵥ v = ((sq (form v) : ℝ) : ℂ) := by
  rw [form_sq, Complex.ofReal_sum]
  simp only [dotProduct]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [sq_cast, Pi.star_apply, RCLike.star_def, mul_comm]

/-- All eigenvalues of the `K`-particle reductions of all states of `N` fermions. -/
def spectrum (ι : Type) [LinearOrder ι] [Fintype ι] (N K : ℕ) : Set ℝ :=
  {l | ∃ ρ : Matrix (Occupied ι N) (Occupied ι N) ℂ, ρ.PosSemidef ∧ ρ.trace = 1 ∧
    ∃ v : Occupied ι K → ℂ, v ≠ 0 ∧ reduced K ρ *ᵥ v = (l : ℂ) • v}

/-- The number bounded in `DensityBound` bounds every eigenvalue. -/
theorem eigenvalue_le {N K : ℕ} {B : ℝ} (h : DensityBound ι N K B) :
    B ∈ upperBounds (spectrum ι N K) := by
  rintro l ⟨ρ,hρ,ht,v,hv,he⟩
  obtain ⟨_,z,rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hρ
  have q := quadratic_form z v
  rw [he, dotProduct_smul, dot_self, smul_eq_mul] at q
  have q' : l * sq (form v) = ∑ j, rayleigh (form v) (form (z j)) := by exact_mod_cast q
  rw [trace_pure] at ht
  have ht' : ∑ j, sq (form (z j)) = 1 := by exact_mod_cast ht
  have b : ∑ j, rayleigh (form v) (form (z j)) ≤ B * sq (form v) := by
    calc _ ≤ ∑ j, B * sq (form v) * sq (form (z j)) :=
          Finset.sum_le_sum fun j _ => h _ _ (form_degree v) (form_degree (z j))
      _ = _ := by rw [← Finset.mul_sum, ht', mul_one]
  exact le_of_mul_le_mul_right (q' ▸ b) (form_pos hv)

/-- The reduction of a state has trace `N.choose K`. -/
theorem trace_reduced {N : ℕ} (K : ℕ) {ρ : Matrix (Occupied ι N) (Occupied ι N) ℂ}
    (hρ : ρ.PosSemidef) : (reduced K ρ).trace = N.choose K * ρ.trace := by
  obtain ⟨_,z,rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hρ
  have sign_norm (A b : Finset ι) : ‖sign A b‖ = 1 := by simp [sign, phase, norm_prod]
  have amplitude (A b : Finset ι) (z : State ι) :
      ‖remove A z b‖^2 = if Disjoint A b then ‖z (A ∪ b)‖^2 else 0 := by
    unfold remove residual
    by_cases h : Disjoint A b
    · rw [if_pos h, Finset.sum_eq_single (A ∪ b)]
      · have e : (A ∪ b) \ b = A := by
          rw [Finset.union_sdiff_right]; exact Finset.sdiff_eq_self_of_disjoint h
        rw [if_pos Finset.subset_union_right, e]
        simp [det, sign_norm]
      · intro s _ hs
        by_cases hb : b ⊆ s
        · have hne : s \ b ≠ A := fun e => hs (by rw [← e, Finset.sdiff_union_of_subset hb])
          rw [if_pos hb]; simp [det, hne]
        · rw [if_neg hb]
      · intro hn; exact absurd (Finset.mem_univ _) hn
    · rw [if_neg h, Finset.sum_eq_zero, norm_zero, zero_pow two_ne_zero]
      intro s _
      by_cases hb : b ⊆ s
      · have hne : s \ b ≠ A := fun e => h (e ▸ Finset.sdiff_disjoint)
        rw [if_pos hb]; simp [det, hne]
      · rw [if_neg hb]
  have count {z : State ι} (hz : Degree N z) :
      ∑ A : Occupied ι K, ∑ b, ‖remove A.1 z b‖^2 = N.choose K * sq z := by
    have one (A : Finset ι) : ∑ b, ‖remove A z b‖^2 = ∑ s, if A ⊆ s then ‖z s‖^2 else 0 := by
      rw [Finset.sum_congr rfl fun b _ => amplitude A b z, ← Finset.sum_filter, ← Finset.sum_filter]
      refine Finset.sum_bij' (fun b _ => A ∪ b) (fun s _ => s \ A) ?_ ?_ ?_ ?_ ?_
      · intro b _; simp
      · intro s _; simp [Finset.disjoint_sdiff]
      · intro b hb
        have := (Finset.mem_filter.mp hb).2
        rw [Finset.union_sdiff_left]; exact Finset.sdiff_eq_self_of_disjoint this.symm
      · intro s hs
        exact Finset.union_sdiff_of_subset (Finset.mem_filter.mp hs).2
      · intro b _; rfl
    rw [Finset.sum_congr rfl fun A _ => one A.1,
      ← Finset.sum_subtype (powersetCard K (univ : Finset ι)) (by simp [Finset.mem_powersetCard])
        (fun A => ∑ s, if A ⊆ s then ‖z s‖^2 else 0), Finset.sum_comm, sq_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const]
    have h4 : (powersetCard K (univ : Finset ι)).filter (· ⊆ s) = powersetCard K s := by
      ext A; simp [Finset.mem_powersetCard, and_comm]
    rw [h4, card_powersetCard, nsmul_eq_mul]
    by_cases e : s.card = N
    · rw [e]
    · rw [hz s e]; simp
  rw [trace_pure, Matrix.trace]
  simp only [Matrix.diag_apply, reduced_pure, ← sq_cast]
  rw [Finset.sum_comm]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact_mod_cast count (form_degree (z j))

/-- A pair that attains the bound gives a pure state whose reduction has that eigenvalue. -/
theorem mem_spectrum {N K : ℕ} {B : ℝ} (h : DensityBound ι N K B) {x z : State ι}
    (hx : Degree K x) (hz : Degree N z) (px : 0 < sq x) (pz : 0 < sq z)
    (he : rayleigh x z = B * sq x * sq z) : B ∈ spectrum ι N K := by
  let t : ℝ := (Real.sqrt (sq z))⁻¹
  have ht : t^2 * sq z = 1 := by
    simp only [t]; rw [inv_pow, Real.sq_sqrt pz.le]; exact inv_mul_cancel₀ pz.ne'
  let y : State ι := t • z
  have hy : Degree N y := fun s hs => by simp [y, hz s hs]
  have hy1 : sq y = 1 := by simp only [y]; rw [sq_scale, ht]
  have res : residual x y = t • residual x z := by
    funext b
    simp only [residual, y, Pi.smul_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs
    · rw [mul_smul_comm]
    · simp
  have hr : rayleigh x y = B * sq x := by
    unfold rayleigh; rw [res, sq_scale]
    have : sq (residual x z) = B * sq x * sq z := he
    rw [this]; linear_combination (B * sq x) * ht
  let u : Unit → Occupied ι N → ℂ := fun _ s => y s.1
  have hu : form (u ()) = y := form_of_degree hy
  let v : Occupied ι K → ℂ := fun A => x A.1
  have hv : form v = x := form_of_degree hx
  let ρ : Matrix (Occupied ι N) (Occupied ι N) ℂ := ∑ j, vecMulVec (u j) (star (u j))
  have q (w : Occupied ι K → ℂ) :
      star w ⬝ᵥ (((B:ℂ) • (1 : Matrix (Occupied ι K) (Occupied ι K) ℂ) - reduced K ρ) *ᵥ w) =
        ((B * sq (form w) - rayleigh (form w) y : ℝ) : ℂ) := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, dot_self,
      quadratic_form, smul_eq_mul]
    simp only [Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit, hu]
    push_cast; ring
  have herm : (reduced K ρ).IsHermitian := by
    refine Matrix.IsHermitian.ext fun A C => ?_
    simp only [ρ, reduced_pure, RCLike.star_def, map_sum, map_mul, starRingEnd_self_apply]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => mul_comm _ _
  have psd : ((B:ℂ) • (1 : Matrix (Occupied ι K) (Occupied ι K) ℂ) - reduced K ρ).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun w => ?_
    · refine Matrix.IsHermitian.sub ?_ herm
      refine Matrix.IsHermitian.ext fun A C => ?_
      by_cases e : A = C
      · subst e; simp
      · simp [e, Ne.symm e]
    · rw [q]
      have b := h (form w) y (form_degree w) hy
      rw [hy1, mul_one] at b
      exact_mod_cast sub_nonneg.mpr b
  refine ⟨ρ, Matrix.posSemidef_iff_eq_sum_vecMulVec.mpr ⟨1, fun _ => u (), by simp [ρ]⟩, ?_, v, ?_, ?_⟩
  · rw [trace_pure]
    simp [hu, hy1]
  · intro h0
    have : sq (form v) = 0 := by rw [h0, form_sq]; simp
    rw [hv] at this; exact px.ne' this
  · have zero := (psd.dotProduct_mulVec_zero_iff v).mp (by rw [q, hv, hr]; simp)
    rw [sub_mulVec, smul_mulVec, one_mulVec] at zero
    exact (sub_eq_zero.mp zero).symm

/-- Wherever the bound with Yang's value holds, that value is the largest eigenvalue. -/
theorem largest_of_bound {m n K : ℕ} (hd : Fintype.card ι = 2*m) (hn : n ≤ m) (hk : K ≤ 2*n)
    (h : DensityBound ι (2*n) K (catalogue m n K)) :
    IsGreatest (spectrum ι (2*n) K) (catalogue m n K) := by
  obtain ⟨x,z,hx,hz,px,pz,e⟩ := slater_attained hd hn hk
  exact ⟨mem_spectrum h hx hz px pz e, eigenvalue_le h⟩

theorem largest_four {m n K : ℕ} (hd : Fintype.card ι = 2*m) (hn : n ≤ m) (hk : K ≤ 2*n)
    (h : K ≤ 4 ∨ 2*n-K ≤ 4) : IsGreatest (spectrum ι (2*n) K) (catalogue m n K) :=
  largest_of_bound hd hn hk (sharp_through_four hd hn hk h).1

theorem largest_twelve {m n K : ℕ} (hd : Fintype.card ι = 2*m) (hn : n ≤ m) (ht : n ≤ 6)
    (hk : K ≤ 2*n) : IsGreatest (spectrum ι (2*n) K) (catalogue m n K) :=
  largest_of_bound hd hn hk (all_twelve hd hn ht hk)

theorem largest_two_holes {n K : ℕ} (hd : Fintype.card ι = 2*(n+1)) (hk : K ≤ 2*n) :
    IsGreatest (spectrum ι (2*n) K) (catalogue (n+1) n K) :=
  largest_of_bound hd (by omega) hk (sharp_two_holes hd rfl hk).1

theorem largest_twenty_two {m n K : ℕ} (hd : Fintype.card ι = 2*m) (hm : m ≤ 11) (hn : n ≤ m)
    (hk : K ≤ 2*n) : IsGreatest (spectrum ι (2*n) K) (catalogue m n K) :=
  largest_of_bound hd hn hk (Color.sharp_through_twenty_two hd hm hn hk).1

end B26.Fock
