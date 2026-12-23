import CornerCode

/-!
# The complement transform at every corner

A corner that does not extend to a table with the given margins has
coefficient zero. The binomial transform gives this value as well. For
few holes these are linear identities for the original polynomial.
-/

namespace B26.Color
open Finset

/-- The table with this corner and zeros elsewhere. -/
def Corner.tab (s : Corner) : Tab := ⟨⟨s.a,s.b,0⟩,⟨s.c,s.d,0⟩,⟨0,0,0⟩⟩

/-- The transform of coefficients under complementation, for all corners. -/
def TransferredAll (p q f m : ℕ) (P Q : Poly Three) (g : Tab → Tab) : Prop :=
  ∀ s : Corner, (if s.Fits p f m then realCoeff Q (s.fill p f m) else 0) =
    (-1:ℝ)^s.size * ∑ t ∈ (grid p p q).toFinset, ((g t).binom s.tab : ℝ) * realCoeff P t

noncomputable section

lemma corner_none {p e m : ℕ} {s : Corner} (h : ∀ t ∈ grid p e m, t.corner ≠ s) (f : Tab → ℂ) :
    cornerCoeff s.tab (fun a b c d => ∑ t ∈ (grid p e m).toFinset,
      f t * a ^ t.u.a * b ^ t.u.b * c ^ t.v.a * d ^ t.v.b) = 0 := by
  simp only [cornerCoeff, extract_sum, ← mul_assoc]
  refine sum_eq_zero fun t ht => ?_
  have ne := h t (List.mem_toFinset.mp ht)
  by_cases a : s.tab.u.a = t.u.a
  · by_cases b : s.tab.u.b = t.u.b
    · by_cases c : s.tab.v.a = t.v.a
      · have d : s.tab.v.b ≠ t.v.b := fun d => ne (by
          cases s
          simp only [Corner.tab] at a b c d
          simp only [Tab.corner, a, b, c, d])
        simp [d]
      · simp [c]
    · simp [b]
  · simp [a]

lemma pivot_all {P Q : Poly Three} {p q f m : ℕ} (hp : Odd p) (hf : Odd f)
    (hq : bidegree p f m Q) (g : Tab → Tab)
    (hg : ∀ t ∈ grid p p q, (g t).cols.a = p ∧ (g t).cols.b = f)
    (h : ∀ A : Mat ℂ, A 2 2 = 1 → evaluate A Q =
      ∑ t ∈ (grid p p q).toFinset, tabCoeff P t * (g t).power (pivot A)) :
    TransferredAll p q f m P Q g := by
  intro s
  split
  next hs => exact pivot_extract hp hf hq g hg h (Corner.fill_mem hs)
  next hs =>
    have none : ∀ t ∈ grid p f m, t.corner ≠ s := fun t ht e => hs (e ▸ Tab.corner_fits ht)
    have e : (fun a b c d => evaluate (chart a b c d) Q) =
        fun a b c d => ∑ t ∈ (grid p p q).toFinset, tabCoeff P t *
          (a+1) ^ (g t).u.a * (b+1) ^ (g t).u.b *
          (c+1) ^ (g t).v.a * (d+1) ^ (g t).v.b := by
      funext a b c d
      rw [h _ (by simp [chart])]
      refine sum_congr rfl fun t ht => ?_
      obtain ⟨c₁,c₂⟩ := hg t (List.mem_toFinset.mp ht)
      rw [chart_pivot hp hf c₁ c₂]
      ring
    have e' := congrArg (cornerCoeff s.tab) e
    simp only [hq.expansion, chart_plain, ← mul_assoc] at e'
    rw [corner_shift] at e'
    have g' := congrArg Complex.re
      ((corner_none none fun t => tabCoeff Q t * (-1:ℂ)^t.cornerSize).symm.trans e')
    rw [Complex.zero_re, Complex.re_sum] at g'
    rw [eq_comm, mul_eq_zero]
    right
    rw [g']
    exact sum_congr rfl fun t _ => by simp [tabCoeff, realCoeff, Complex.mul_re]

variable {P Q S : Poly Three} {p q r : ℕ}

lemma Shape.transferAllQ (h : Shape p q r P Q S) (hp : Odd p) :
    TransferredAll p q p (p+r) P Q id := by
  refine pivot_all hp hp h.weightQ id ?_ ?_
  · intro u hu
    have e := (mem_tables.mp hu).2
    exact ⟨congrArg Row.a e, congrArg Row.b e⟩
  · intro A hA
    rw [← h.crossQ A hA]
    exact h.expansion _

lemma Shape.transferAllS (h : Shape p q r P Q S) (hp : Odd p) (hq : Odd q) :
    TransferredAll p q q (q+r) P S Tab.rot := by
  refine pivot_all hp hq h.weightS Tab.rot ?_ ?_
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

end
end B26.Color
