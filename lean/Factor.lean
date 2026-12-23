import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.LinearCombination

/-!
Every complex matrix is `K Lᴴ`, where `K Kᴴ` and `L Lᴴ` are the square roots of
`X Xᴴ` and `Xᴴ X`. The products inherit the size of `X` and its symmetry.
-/
namespace B26.Reflect
open Matrix Finset
open scoped ComplexOrder MatrixOrder
noncomputable section
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem exists_factor (X : Matrix α α ℂ) : ∃ K L : Matrix α α ℂ,
    X = K * Lᴴ ∧ (K * Kᴴ) * (K * Kᴴ) = X * Xᴴ ∧ (L * Lᴴ) * (L * Lᴴ) = Xᴴ * X := by
  have hP : (Xᴴ * X).PosSemidef := posSemidef_conjTranspose_mul_self X
  have hA := hP.isHermitian
  let V : Matrix α α ℂ := hA.eigenvectorUnitary
  let e : α → ℝ := hA.eigenvalues
  have he : ∀ i, 0 ≤ e i := hP.eigenvalues_nonneg
  let r : α → ℝ := fun i => Real.sqrt (Real.sqrt (e i))
  have hr : ∀ i, r i * r i * (r i * r i) = e i := fun i => by
    simp only [r,Real.mul_self_sqrt (Real.sqrt_nonneg _),Real.mul_self_sqrt (he i)]
  let D : (α → ℝ) → Matrix α α ℂ := fun f => diagonal fun i => (f i : ℂ)
  have hD (f g : α → ℝ) : D f * D g = D (fun i => f i * g i) := by
    simp [D,diagonal_mul_diagonal]
  have hDs (f : α → ℝ) : (D f)ᴴ = D f := by
    simp only [D,diagonal_conjTranspose]
    congr 1; funext i; simp
  have hV : Vᴴ * V = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hV' : V * Vᴴ = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hs : Xᴴ * X = V * D e * Vᴴ := by
    have := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have hXV : (X * V)ᴴ * (X * V) = D e := by
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Xᴴ,hs]
    simp only [Matrix.mul_assoc]
    rw [hV,Matrix.mul_one,← Matrix.mul_assoc,hV,Matrix.one_mul]
  -- columns with eigenvalue zero vanish
  let c : α → ℝ := fun i => (r i)⁻¹ * r i
  have hc : (X * V) * D c = X * V := by
    ext a i
    rw [mul_diagonal]
    by_cases h : r i = 0
    · have h0 : e i = 0 := by rw [← hr i,h]; ring
      have hh := congrFun (congrFun hXV i) i
      simp only [D,diagonal_apply_eq,h0,Matrix.mul_apply,conjTranspose_apply] at hh
      have hz : ∑ j, ‖(X * V) j i‖^2 = 0 := by
        have h2 : ((∑ j, ‖(X * V) j i‖^2 : ℝ) : ℂ) = 0 := by
          push_cast
          rw [← Complex.ofReal_zero,← hh]
          exact sum_congr rfl fun j _ => (Complex.conj_mul' _).symm
        exact_mod_cast h2
      have := (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hz a (mem_univ a)
      have : (X * V) a i = 0 := by simpa using this
      rw [this,zero_mul]
    · simp [c,h]
  refine ⟨X * V * D (fun i => (r i)⁻¹),V * D r,?_,?_,?_⟩
  · rw [conjTranspose_mul,hDs,Matrix.mul_assoc,← Matrix.mul_assoc (D _) (D _),hD,
      ← Matrix.mul_assoc]
    change X = (X * V) * D c * Vᴴ
    rw [hc,Matrix.mul_assoc,hV',Matrix.mul_one]
  · rw [conjTranspose_mul,hDs]
    have h1 : X * V * D (fun i => (r i)⁻¹) * (D (fun i => (r i)⁻¹) * (X * V)ᴴ) *
        (X * V * D (fun i => (r i)⁻¹) * (D (fun i => (r i)⁻¹) * (X * V)ᴴ)) =
        X * V * (D (fun i => (r i)⁻¹) * D (fun i => (r i)⁻¹) * ((X * V)ᴴ * (X * V)) *
          (D (fun i => (r i)⁻¹) * D (fun i => (r i)⁻¹))) * (X * V)ᴴ := by
      simp only [Matrix.mul_assoc]
    rw [h1,hXV,hD,hD,hD]
    have h2 : (fun i => (r i)⁻¹ * (r i)⁻¹ * e i * ((r i)⁻¹ * (r i)⁻¹)) = c := by
      funext i
      simp only [c,← hr i]
      by_cases h : r i = 0
      · simp [h]
      · field_simp
    rw [h2,hc,conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc X,hV',Matrix.mul_one]
  · rw [conjTranspose_mul,hDs,hs]
    have h1 : V * D r * (D r * Vᴴ) * (V * D r * (D r * Vᴴ)) =
        V * (D r * D r * (Vᴴ * V) * (D r * D r)) * Vᴴ := by simp only [Matrix.mul_assoc]
    rw [h1,hV,Matrix.mul_one,hD,hD]
    congr 3
    funext i; exact hr i

/-- If `P` is a positive square root and `S` is a diagonal sign matrix commuting with the
square, then `S` commutes with `P`. In coordinates, `P` vanishes between the two classes. -/
theorem root_block {P Q : Matrix α α ℂ} (hP : P.PosSemidef) (h : P * P = Q)
    (s : α → ℤˣ) (hQ : ∀ a b, s a ≠ s b → Q a b = 0) (a b : α) (hab : s a ≠ s b) :
    P a b = 0 := by
  let S : Matrix α α ℂ := diagonal fun a => ((s a : ℤ) : ℂ)
  have hsq (u : ℤˣ) : ((u : ℤ) : ℂ) * ((u : ℤ) : ℂ) = 1 := by
    rcases Int.units_eq_one_or u with rfl|rfl <;> simp
  have hS : S * S = 1 := by simp [S,diagonal_mul_diagonal,hsq]
  have hSs : Sᴴ = S := by
    simp only [S,diagonal_conjTranspose]
    congr 1; funext i; simp
  have hcon (M : Matrix α α ℂ) (a b : α) : (S * M * S) a b =
      ((s a : ℤ) : ℂ) * M a b * ((s b : ℤ) : ℂ) := by
    rw [mul_diagonal,diagonal_mul]
  have hQ' : S * Q * S = Q := by
    ext a b
    rw [hcon]
    by_cases e : s a = s b
    · rw [e]; linear_combination (Q a b) * hsq (s b)
    · rw [hQ a b e]; ring
  have hP' : (S * P * S).PosSemidef := by
    have := hP.mul_mul_conjTranspose_same S
    rwa [hSs] at this
  have e : S * P * S = P := by
    apply (CFC.mul_self_eq_mul_self_iff _ _ hP'.nonneg hP.nonneg).mp
    rw [h,← hQ',← h]
    have : S * P * S * (S * P * S) = S * P * (S * S) * P * S := by simp only [Matrix.mul_assoc]
    rw [this,hS,Matrix.mul_one,Matrix.mul_assoc S P P]
  have := congrFun (congrFun e a) b
  rw [hcon] at this
  have hs : ((s a : ℤ) : ℂ) * ((s b : ℤ) : ℂ) = -1 := by
    rcases Int.units_eq_one_or (s a) with h1|h1 <;> rcases Int.units_eq_one_or (s b) with h2|h2
    · exact absurd (h1.trans h2.symm) hab
    · simp [h1,h2]
    · simp [h1,h2]
    · exact absurd (h1.trans h2.symm) hab
  linear_combination (-1/2 : ℂ) * this + (1/2 : ℂ) * P a b * hs

/-- The squared Hilbert–Schmidt norm. -/
def hs (X : Matrix α α ℂ) : ℝ := ∑ a, ∑ b, ‖X a b‖^2

omit [DecidableEq α] in
lemma hs_trace (X : Matrix α α ℂ) : ((hs X : ℝ) : ℂ) = (X * Xᴴ).trace := by
  simp only [hs,trace,diag_apply,Matrix.mul_apply,conjTranspose_apply]
  push_cast
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => (Complex.mul_conj' _).symm

omit [DecidableEq α] in
lemma hs_nn (X : Matrix α α ℂ) : 0 ≤ hs X :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq α] in
lemma hs_eq_zero {X : Matrix α α ℂ} (h : hs X ≤ 0) : X = 0 := by
  have h0 := le_antisymm h (hs_nn X)
  ext a b
  have h1 := (sum_eq_zero_iff_of_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _).mp h0
    a (mem_univ a)
  have h2 := (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp h1 b (mem_univ b)
  simpa using h2

omit [DecidableEq α] in
lemma gram_herm (K : Matrix α α ℂ) : (K * Kᴴ)ᴴ = K * Kᴴ := by
  rw [conjTranspose_mul,conjTranspose_conjTranspose]

omit [DecidableEq α] in
lemma hs_left {K X : Matrix α α ℂ} (h : (K * Kᴴ) * (K * Kᴴ) = X * Xᴴ) :
    hs (K * Kᴴ) = hs X := by
  have : ((hs (K * Kᴴ) : ℝ) : ℂ) = ((hs X : ℝ) : ℂ) := by
    rw [hs_trace,hs_trace,gram_herm,h]
  exact_mod_cast this

omit [DecidableEq α] in
lemma hs_right {L X : Matrix α α ℂ} (h : (L * Lᴴ) * (L * Lᴴ) = Xᴴ * X) :
    hs (L * Lᴴ) = hs X := by
  have : ((hs (L * Lᴴ) : ℝ) : ℂ) = ((hs X : ℝ) : ℂ) := by
    rw [hs_trace,hs_trace,gram_herm,h,trace_mul_comm]
  exact_mod_cast this

omit [DecidableEq α] in
/-- The distance between the two factors is measured by three traces. -/
lemma hs_sub (K L : Matrix α α ℂ) :
    hs (K - L) = (K * Kᴴ).trace.re + (L * Lᴴ).trace.re - 2 * (K * Lᴴ).trace.re := by
  have h1 : ((hs (K - L) : ℝ) : ℂ) =
      (K * Kᴴ).trace + (L * Lᴴ).trace - ((K * Lᴴ).trace + (L * Kᴴ).trace) := by
    rw [hs_trace,conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,trace_sub,
      trace_sub,trace_sub]
    ring
  have h2 : (L * Kᴴ).trace.re = (K * Lᴴ).trace.re := by
    have : (L * Kᴴ).trace = star (K * Lᴴ).trace := by
      rw [← trace_conjTranspose,conjTranspose_mul,conjTranspose_conjTranspose]
    rw [this]; simp
  have h3 := congrArg Complex.re h1
  simp only [Complex.ofReal_re,Complex.sub_re,Complex.add_re,h2] at h3
  linarith

/-! ## The reflection inequality -/

variable {γ : Type*} [Fintype γ]

/-- A trilinear form given by the square of one real tensor `e`. -/
def kernel (e : γ → ℝ) (f g h : γ → α) (X Y Z : Matrix α α ℂ) : ℂ :=
  ∑ c, ∑ d, (e c : ℂ) * (e d : ℂ) * (X (f c) (f d) * Y (g c) (g d) * Z (h c) (h d))

/-- One factor, tested against the tensor. -/
def half (e : γ → ℝ) (f g h : γ → α) (K₁ K₂ K₃ : Matrix α α ℂ) (t : α × α × α) : ℂ :=
  ∑ c, (e c : ℂ) * (K₁ (f c) t.2.2 * K₂ (g c) t.2.1 * K₃ (h c) t.1)

omit [DecidableEq α] in
lemma kernel_half (e : γ → ℝ) (f g h : γ → α) (K₁ K₂ K₃ L₁ L₂ L₃ : Matrix α α ℂ) :
    kernel e f g h (K₁ * L₁ᴴ) (K₂ * L₂ᴴ) (K₃ * L₃ᴴ) =
      ∑ t, half e f g h K₁ K₂ K₃ t * star (half e f g h L₁ L₂ L₃ t) := by
  simp only [kernel,half,star_sum,sum_mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  simp only [Matrix.mul_apply,conjTranspose_apply,Fintype.sum_prod_type,mul_sum,
    sum_mul]
  refine sum_congr rfl fun i _ => ?_
  refine sum_congr rfl fun j _ => ?_
  refine sum_congr rfl fun k _ => ?_
  simp only [star_mul',Complex.star_def,Complex.conj_ofReal]
  ring

omit [DecidableEq α] in
theorem reflect (e : γ → ℝ) (f g h : γ → α) (K₁ K₂ K₃ L₁ L₂ L₃ : Matrix α α ℂ) :
    ‖kernel e f g h (K₁ * L₁ᴴ) (K₂ * L₂ᴴ) (K₃ * L₃ᴴ)‖^2 ≤
      ‖kernel e f g h (K₁ * K₁ᴴ) (K₂ * K₂ᴴ) (K₃ * K₃ᴴ)‖ *
      ‖kernel e f g h (L₁ * L₁ᴴ) (L₂ * L₂ᴴ) (L₃ * L₃ᴴ)‖ := by
  have hd (K₁ K₂ K₃ : Matrix α α ℂ) :
      ‖kernel e f g h (K₁ * K₁ᴴ) (K₂ * K₂ᴴ) (K₃ * K₃ᴴ)‖ =
        ∑ t, ‖half e f g h K₁ K₂ K₃ t‖^2 := by
    rw [kernel_half]
    have : ∑ t, half e f g h K₁ K₂ K₃ t * star (half e f g h K₁ K₂ K₃ t) =
        ((∑ t, ‖half e f g h K₁ K₂ K₃ t‖^2 : ℝ) : ℂ) := by
      push_cast
      exact sum_congr rfl fun t _ => Complex.mul_conj' _
    rw [this,Complex.norm_real,Real.norm_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)]
  rw [hd,hd,kernel_half]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul,norm_star]
  exact sum_mul_sq_le_sq_mul_sq ..

end
end B26.Reflect
