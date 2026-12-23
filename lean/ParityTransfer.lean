import FamilyBound

/-!
# The complement transform for degrees of any parity

The transform picks up the sign (-1)^(p+f). If it is negative, the part
checks hold for the negative of the polynomial.
-/

namespace B26.Color
open Finset B26.Fock MvPolynomial
noncomputable section
open scoped Polynomial

lemma chart_pivot_sign {t : Tab} {p f : ℕ} {e : ℝ} (he : (-1:ℝ)^(p+f) = e) (hc : t.cols.a = p)
    (hd : t.cols.b = f) (a b c d : ℂ) :
    t.power (pivot (chart a b c d)) =
      e * ((a+1) ^ t.u.a * (b+1) ^ t.u.b * (c+1) ^ t.v.a * (d+1) ^ t.v.b) := by
  have h : (-1:ℂ) ^ (t.u.a+t.v.a+t.w.a) * (-1:ℂ) ^ (t.u.b+t.v.b+t.w.b) = e := by
    change (-1:ℂ) ^ t.cols.a * (-1:ℂ) ^ t.cols.b = e
    rw [hc, hd, ← pow_add, ← he]
    push_cast
    rfl
  simp only [pow_add] at h
  have key (x : ℂ) (n : ℕ) : (-x-1)^n = (-1)^n * (x+1)^n := by
    rw [← neg_pow, show -x-1 = -(x+1) by ring]
  simp [chart, pivot, Tab.power, key]
  calc
    _ = ((-1:ℂ)^t.u.a * (-1:ℂ)^t.v.a * (-1:ℂ)^t.w.a *
        ((-1:ℂ)^t.u.b * (-1:ℂ)^t.v.b * (-1:ℂ)^t.w.b)) *
        ((a+1) ^ t.u.a * (b+1) ^ t.u.b * (c+1) ^ t.v.a * (d+1) ^ t.v.b) := by ring
    _ = _ := by rw [h]

variable {P Q S : Poly Three} {p q f m r : ℕ} {e : ℝ}

lemma realCoeff_neg (P : Poly Three) (t : Tab) : realCoeff (-P) t = -realCoeff P t := by
  simp [realCoeff]

/-- The transform with its sign, at every corner. -/
lemma pivot_all_sign (he : (-1:ℝ)^(p+f) = e)
    (hq : bidegree p f m Q) (g : Tab → Tab)
    (hg : ∀ t ∈ grid p p q, (g t).cols.a = p ∧ (g t).cols.b = f)
    (h : ∀ A : Mat ℂ, A 2 2 = 1 → evaluate A Q =
      ∑ t ∈ (grid p p q).toFinset, tabCoeff P t * (g t).power (pivot A)) (s : Corner) :
    (if s.Fits p f m then realCoeff Q (s.fill p f m) else 0) =
      e * ((-1:ℝ)^s.size * ∑ t ∈ (grid p p q).toFinset, ((g t).binom s.tab : ℝ) * realCoeff P t) := by
  have v : (fun a b c d => evaluate (chart a b c d) Q) =
      fun a b c d => ∑ t ∈ (grid p p q).toFinset, (e * tabCoeff P t) *
        (a+1) ^ (g t).u.a * (b+1) ^ (g t).u.b *
        (c+1) ^ (g t).v.a * (d+1) ^ (g t).v.b := by
    funext a b c d
    rw [h _ (by simp [chart])]
    refine sum_congr rfl fun t ht => ?_
    obtain ⟨c₁,c₂⟩ := hg t (List.mem_toFinset.mp ht)
    rw [chart_pivot_sign he c₁ c₂]
    ring
  have val (z : Tab) (e' : tabCoeff Q z * (-1:ℂ)^z.cornerSize =
      ∑ t ∈ (grid p p q).toFinset, ((g t).binom z : ℂ) * (e * tabCoeff P t)) :
      realCoeff Q z = e * ((-1:ℝ)^z.cornerSize *
        ∑ t ∈ (grid p p q).toFinset, ((g t).binom z : ℝ) * realCoeff P t) := by
    have u : (-1:ℂ)^z.cornerSize * (-1:ℂ)^z.cornerSize = 1 := by rw [← mul_pow]; norm_num
    have k : tabCoeff Q z = ((e * (-1:ℝ)^z.cornerSize : ℝ) : ℂ) *
        ∑ t ∈ (grid p p q).toFinset, ((g t).binom z : ℂ) * tabCoeff P t := by
      have w : ∑ t ∈ (grid p p q).toFinset, ((g t).binom z : ℂ) * (e * tabCoeff P t) =
          e * ∑ t ∈ (grid p p q).toFinset, ((g t).binom z : ℂ) * tabCoeff P t := by
        rw [mul_sum]
        exact sum_congr rfl fun t _ => by ring
      rw [w] at e'
      push_cast
      linear_combination (-1:ℂ)^z.cornerSize * e' - tabCoeff Q z * u
    rw [show realCoeff Q z = (tabCoeff Q z).re from rfl, k, Complex.re_ofReal_mul,
      Complex.re_sum, mul_assoc]
    congr 2
    exact sum_congr rfl fun t _ => by simp [tabCoeff, realCoeff, Complex.mul_re]
  split
  next hs =>
    have mem := Corner.fill_mem hs
    have e' := congrArg (cornerCoeff (s.fill p f m)) v
    rw [chart_extract mem hq, corner_shift] at e'
    exact val _ e'
  next hs =>
    have none : ∀ t ∈ grid p f m, t.corner ≠ s := fun t ht e => hs (e ▸ Tab.corner_fits ht)
    have e' := congrArg (cornerCoeff s.tab) v
    simp only [hq.expansion, chart_plain, ← mul_assoc] at e'
    rw [corner_shift] at e'
    have g' := congrArg Complex.re
      ((corner_none none fun t => tabCoeff Q t * (-1:ℂ)^t.cornerSize).symm.trans e')
    rw [Complex.zero_re, Complex.re_sum] at g'
    rw [mul_left_comm, eq_comm, mul_eq_zero]
    right
    rw [mul_sum, g']
    exact sum_congr rfl fun t _ => by
      rw [← mul_assoc, mul_comm e, mul_assoc]
      simp [tabCoeff, realCoeff, Complex.mul_re]

lemma Shape.transferQ' (h : Shape p q r P Q S) : TransferredAll p q p (p+r) P Q id := by
  intro s
  have k := pivot_all_sign (e := 1) (by rw [← two_mul, pow_mul]; norm_num) h.weightQ id
    (P := P) (p := p) (q := q) ?_ ?_ s
  · rwa [one_mul] at k
  · intro u hu
    have e := (mem_tables.mp hu).2
    exact ⟨congrArg Row.a e, congrArg Row.b e⟩
  · intro A hA
    rw [← h.crossQ A hA]
    exact h.expansion _

lemma Shape.turned (h : Shape p q r P Q S) (he : (-1:ℝ)^(p+q) = e) (s : Corner) :
    (if s.Fits p q (q+r) then realCoeff S (s.fill p q (q+r)) else 0) =
      e * ((-1:ℝ)^s.size * ∑ t ∈ (grid p p q).toFinset,
        ((Tab.rot t).binom s.tab : ℝ) * realCoeff P t) := by
  refine pivot_all_sign he h.weightS Tab.rot ?_ ?_ s
  · intro u hu
    have e := (mem_tables.mp hu).2
    have a := congrArg Row.a e
    have c := congrArg Row.c e
    change u.u.a + u.w.a + u.v.a = p ∧ u.u.c + u.w.c + u.v.c = q
    change u.u.a + u.v.a + u.w.a = p at a
    change u.u.c + u.v.c + u.w.c = q at c
    omega
  · intro A hA
    rw [← h.crossS A hA, h.expansion]
    simp only [power_rotate]

lemma Shape.transferS' (h : Shape p q r P Q S) (hpq : Even (p+q)) :
    TransferredAll p q q (q+r) P S Tab.rot := fun s => by
  rw [h.turned hpq.neg_one_pow, one_mul]

/-- With total degree odd the transform gives the negative polynomial. -/
lemma Shape.transferNeg (h : Shape p q r P Q S) (hpq : Odd (p+q)) :
    TransferredAll p q q (q+r) P (-S) Tab.rot := fun s => by
  have k := h.turned hpq.neg_one_pow s
  rw [neg_one_mul] at k
  rw [← neg_neg (_ * _), ← k]
  split
  · exact realCoeff_neg ..
  · exact neg_zero.symm

/-- Rows for the negative polynomial have the negative values. -/
lemma growWeight_neg (s : Corner) (l : ℕ) :
    growWeight (-S) p f m s l = -growWeight S p f m s l := by
  unfold growWeight
  split
  · rw [realCoeff_neg, mul_neg]
  · rw [neg_zero]

lemma rowValue_neg {K : ℕ} {poly : Tab → Tab → ℤ[X]} {v : PackedTest × ℕ} {x : ℝ} :
    rowValue K poly (spread p f (growWeight (-S) p f m)) x v =
      -rowValue K poly (spread p f (growWeight S p f m)) x v := by
  have w : spread p f (growWeight (-S) p f m) = fun n => -spread p f (growWeight S p f m) n := by
    funext n
    simp only [spread, growWeight_neg]
  rw [w]
  simp only [rowValue, Packed.form, Polynomial.sum, mul_neg, sum_neg_distrib]

lemma sumWith_neg {α : Type} (l : List α) (f : α → ℝ) :
    sumWith (·+·) 0 l (fun i => -f i) = -sumWith (·+·) 0 l f := by
  induction l with
  | nil => exact neg_zero.symm
  | cons a t ih =>
    change -f a + sumWith (·+·) 0 t (fun i => -f i) = -(f a + sumWith (·+·) 0 t f)
    rw [ih, neg_add]

end
end B26.Color
