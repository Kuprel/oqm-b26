import Overlaps
import EmptyCorner

/-!
# Reading overlaps from tables

Curves of substitutions read the self moments of y, its mixed moments
with a second state and the same moments times the attained value. Each
coefficient is an integer combination of the coefficients of tables. For
the polynomial of (y,y,holes x) the curves are moved through the
particle–hole substitution first, which keeps them in closed form.
-/

namespace B26.Color
open Finset B26.Fock Polynomial

/-- Self moments, valid for any third state. -/
def readSelf (k : ℕ) (t : Tab) : ℤ :=
  if t.u.c = 0 ∧ t.v.c = 0 ∧ t.w.a = 0 ∧ t.w.b = 0 ∧ t.v.a = k then (-1)^k else 0

/-- Self moments times the value. -/
def readSelfMerged (k : ℕ) (t : Tab) : ℤ := if t.w.a = 0 ∧ t.v.a = k then (-1)^k else 0

def readMixed (k : ℕ) (t : Tab) : ℤ :=
  if t.u.b = 0 ∧ t.v.a = 0 ∧ t.v.c = 0 ∧ t.w.b = 0 ∧ t.w.a = k then (-1)^k else 0

def readMixedMerged (k : ℕ) (t : Tab) : ℤ := if t.v.a = 0 ∧ t.w.a = k then (-1)^k else 0

/-- Mixed moments of the companion pair, times the value. -/
def readCorner (p k : ℕ) (t : Tab) : ℤ := (t.u.a.choose (p-k) : ℕ)

/-! The same readings after the third state is replaced by its complement. -/

def holeSelfMerged (k : ℕ) (t : Tab) : ℤ :=
  if t.u.b = 0 ∧ t.v.b = 0 ∧ t.w.a = 0 ∧ t.v.a = k then -(-1)^k else 0

def holeMixed (p k : ℕ) (t : Tab) : ℤ :=
  if t.u.b = 0 ∧ t.v.a = 0 ∧ t.v.c = 0 ∧ t.w.b = 0 then (t.u.a.choose (p-k) : ℕ) else 0

def holeMixedMerged (p k : ℕ) (t : Tab) : ℤ :=
  if t.u.b = 0 ∧ t.v.b = 0 then -(t.u.a.choose (p-k) : ℕ) else 0

def holeCorner (k : ℕ) (t : Tab) : ℤ :=
  if t.u.b = 0 ∧ t.v.a = 0 ∧ t.v.b = 0 ∧ t.w.a = k then -(-1)^k else 0

noncomputable section

/-- The coefficient of a power along a curve, as a combination of table coefficients. -/
theorem read_curve {P Q S : Poly Three} {p q r n : ℕ} (h : Shape p q r P Q S)
    {M : ℂ → Mat ℂ} {u : ℕ → Tab → ℤ} {c : ℕ → ℝ}
    (hu : ∀ t ∈ grid p p q, ∀ z, t.power (M z) = ∑ k ∈ range n, (u k t : ℂ) * z^k)
    (hc : ∀ z, evaluate (M z) P = ∑ k ∈ range n, (c k : ℂ) * z^k) {k : ℕ} (hk : k < n) :
    c k = ∑ t ∈ (grid p p q).toFinset, (u k t : ℝ) * realCoeff P t := by
  have e : (∑ k ∈ range n, C (c k : ℂ) * X^k : ℂ[X]) =
      ∑ t ∈ (grid p p q).toFinset, C (tabCoeff P t) * ∑ k ∈ range n, C (u k t : ℂ) * X^k := by
    refine Polynomial.funext fun z => ?_
    simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    rw [← hc, h.expansion]
    exact sum_congr rfl fun t ht => by rw [hu t (List.mem_toFinset.mp ht)]
  have f := congrArg (fun a : ℂ[X] => a.coeff k) e
  simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
    sum_ite_eq, mem_range, hk, if_true] at f
  have g := congrArg Complex.re f
  rw [Complex.ofReal_re, Complex.re_sum] at g
  refine g.trans (sum_congr rfl fun t _ => ?_)
  simp [tabCoeff, realCoeff, Complex.mul_re, mul_comm]

variable {ι : Type} [LinearOrder ι] [Fintype ι]

/-- The three polynomials of a pair need no maximality. -/
theorem orbit_shape {p q r : ℕ} {y v : State ι} (hy : Degree p y) (hv : Degree q v)
    (ny : Fock.sq y = 1) (nv : Fock.sq v = 1) (hd : Fintype.card ι = p+q+r) :
    Shape p q r (orbit y y v) (orbit y y (holes v)) (orbit y v (holes y)) where
  pos := positive_orbit _ _ _
  posQ := positive_orbit _ _ _
  posS := positive_orbit _ _ _
  weight := orbit_bidegree hy hy hv
  weightQ := orbit_bidegree hy hy (holes_degree (by omega) hv)
  weightS := orbit_bidegree hy hv (holes_degree (by omega) hy)
  realP A := evaluate_flip A _ _ _
  realQ A := evaluate_flip A _ _ _
  realS A := evaluate_flip A _ _ _
  swap := evaluate_swap hy v
  swapQ := evaluate_swap hy (holes v)
  crossQ A hA := cross_orbit _ A hA y y hv
  crossS := evaluate_complement hy hv
  unit := by simp [evaluate_eye, ny, nv]
  moments := orbit_moments hy hy hv ny ny nv

/-- Complementing twice changes at most a sign, which the orbit does not see. -/
lemma pivot_twice {p q : ℕ} {x : State ι} (hx : Degree p x) (hd : Fintype.card ι = p+q)
    (y : State ι) (A : Mat ℂ) (hA : A 2 2 = 1) :
    evaluate (pivot A) (orbit y y (holes x)) = evaluate A (orbit y y x) := by
  have e : evaluate (pivot A) (orbit y y (holes x)) =
      evaluate A (orbit y y (holes (holes x))) := cross_orbit _ A hA y y (holes_degree hd hx)
  rw [e, holes_twice hx hd, evaluate_last_smul, pow_right_comm, neg_sq, one_pow, one_pow,
    Complex.ofReal_one, one_mul]

section Powers

/-- Row sums and column sums of a table with margins p, p and q. -/
lemma grid_sums {p q : ℕ} {t : Tab} (h : t ∈ grid p p q) :
    t.u.a + t.u.b + t.u.c = p ∧ t.v.a + t.v.b + t.v.c = p ∧ t.w.a + t.w.b + t.w.c = q ∧
    t.u.a + t.v.a + t.w.a = p ∧ t.u.b + t.v.b + t.w.b = p ∧ t.u.c + t.v.c + t.w.c = q := by
  have e := mem_tables.mp h
  exact ⟨congrArg Row.a e.1, congrArg Row.b e.1, congrArg Row.c e.1,
    congrArg Row.a e.2, congrArg Row.b e.2, congrArg Row.c e.2⟩

lemma sum_single {m n : ℕ} (hm : m < n) (P : Prop) [Decidable P] (s : ℕ → ℤ) (z : ℂ) :
    ∑ k ∈ range n, ((if P ∧ m = k then s k else 0 : ℤ) : ℂ) * z^k =
      if P then (s m : ℂ) * z^m else 0 := by
  by_cases h : P
  · simp only [h, true_and, if_true]
    rw [sum_eq_single_of_mem m (mem_range.mpr hm)]
    · simp
    · intro k _ hk
      simp [Ne.symm hk]
  · simp [h]

lemma sum_binomial {p m n : ℕ} (h : m + n = p) (z : ℂ) :
    ∑ k ∈ range (p+1), ((m.choose (p-k) : ℕ) : ℂ) * z^k = (1+z)^m * z^n := by
  subst h
  rw [← sum_range_reflect, add_pow, sum_mul,
    ← sum_subset (range_mono (show m+1 ≤ m+n+1 by omega))]
  · refine sum_congr rfl fun k hk => ?_
    have hk := mem_range.mp hk
    rw [show m+n-(m+n+1-1-k) = k by omega, one_pow, one_mul, mul_right_comm, ← pow_add,
      show m-k+n = m+n+1-1-k by omega, mul_comm]
  · intro k hk hm
    have hk := mem_range.mp hk
    have hm : ¬ k < m+1 := fun h => hm (mem_range.mpr h)
    rw [show m+n-(m+n+1-1-k) = k by omega, Nat.choose_eq_zero_of_lt (by omega)]
    simp

end Powers

end
end B26.Color
