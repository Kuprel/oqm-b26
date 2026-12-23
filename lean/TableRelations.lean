import TableExpansion
import GramCode

/-!
# Coefficient relations from a repeated input

There are only two operations to check. Exchanging the first two
columns negates a coefficient. Transposition conjugates it.
-/

namespace B26.Color
open Finset
open scoped ComplexConjugate

def Tab.flip (t : Tab) : Tab :=
  ⟨⟨t.u.a,t.v.a,t.w.a⟩,⟨t.u.b,t.v.b,t.w.b⟩,⟨t.u.c,t.v.c,t.w.c⟩⟩

def Tab.changeCols (t : Tab) : Tab :=
  ⟨⟨t.u.b,t.u.a,t.u.c⟩,⟨t.v.b,t.v.a,t.v.c⟩,⟨t.w.b,t.w.a,t.w.c⟩⟩

lemma Tab.flip_flip (t : Tab) : t.flip.flip = t := rfl
lemma Tab.changeCols_twice (t : Tab) : t.changeCols.changeCols = t := rfl

lemma flip_grid {p f d : ℕ} {t : Tab} (h : t ∈ grid p f d) : t.flip ∈ grid p f d := by
  obtain ⟨a,b⟩ := mem_tables.mp h
  exact mem_tables.mpr ⟨b,a⟩

lemma changeCols_grid {p d : ℕ} {t : Tab} (h : t ∈ grid p p d) : t.changeCols ∈ grid p p d := by
  obtain ⟨a,b⟩ := mem_tables.mp h
  have e : t.changeCols.rows = t.rows := by
    simp [Tab.rows, Tab.changeCols, Row.size, add_comm]
  exact mem_tables.mpr ⟨e.trans a, Row.ext (congrArg Row.b b) (congrArg Row.a b)
    (by have e' := congrArg Row.c b; exact e')⟩

noncomputable section

lemma reindex_grid {p e d : ℕ} (f : Tab → ℂ) (g : Tab → Tab) (i : ∀ t, g (g t) = t)
    (h : ∀ {t}, t ∈ grid p e d → g t ∈ grid p e d) :
    ∑ t ∈ (grid p e d).toFinset, f t = ∑ t ∈ (grid p e d).toFinset, f (g t) := by
  apply sum_bij' (fun i _ => g i) (fun i _ => g i)
  · exact fun _ hi => List.mem_toFinset.mpr (h (List.mem_toFinset.mp hi))
  · exact fun _ hi => List.mem_toFinset.mpr (h (List.mem_toFinset.mp hi))
  · exact fun _ _ => i _
  · exact fun _ _ => i _
  · exact fun j _ => (congrArg f (i j)).symm

lemma Tab.power_adj (t : Tab) (A : Mat ℂ) :
    conj (t.flip.power (adj A)) = t.power A := by
  simp [Tab.power, Tab.flip, adj]
  ring

lemma Tab.power_cols (t : Tab) (A : Mat ℂ) :
    t.changeCols.power (mm A s12) = t.power A := by
  simp [Tab.power, Tab.changeCols, mm, s12, eye]
  ring

variable {P Q S : Poly Three} {p q r : ℕ}

lemma Shape.expansion (h : Shape p q r P Q S) (A : Mat ℂ) :
    evaluate A P = ∑ t ∈ (grid p p q).toFinset, tabCoeff P t * t.power A :=
  h.weight.expansion _

/-- A polynomial that is real on Hermitian matrices has symmetric coefficients. -/
lemma Hermitian.flip_coeff {f d : ℕ} (hb : bidegree p f d P) (h : Hermitian P)
    {t : Tab} (ht : t ∈ grid p f d) : realCoeff P t.flip = realCoeff P t := by
  have ex (A : Mat ℂ) : evaluate A P = ∑ t ∈ (grid p f d).toFinset, tabCoeff P t * t.power A :=
    hb.expansion _
  have e : conj (tabCoeff P t.flip) = tabCoeff P t := by
    refine table_unique (grid p f d).toFinset (fun s => conj (tabCoeff P s.flip))
      (tabCoeff P) ?_ t (List.mem_toFinset.mpr ht)
    intro A
    have g := congrArg (starRingEnd ℂ) (h A)
    rw [ex, reindex_grid _ Tab.flip Tab.flip_flip flip_grid, ex] at g
    simpa only [map_sum, map_mul, Tab.power_adj, starRingEnd_self_apply] using g
  simpa only [tabCoeff, realCoeff, Complex.conj_re] using congrArg Complex.re e

lemma Shape.flip_coeff (h : Shape p q r P Q S) {t : Tab} (ht : t ∈ grid p p q) :
    realCoeff P t.flip = realCoeff P t :=
  Hermitian.flip_coeff h.weight h.realP ht

lemma Shape.cols_coeff (h : Shape p q r P Q S) (hp : Odd p) {t : Tab} (ht : t ∈ grid p p q) :
    realCoeff P t.changeCols = -realCoeff P t := by
  have e : tabCoeff P t.changeCols = -tabCoeff P t := by
    refine table_unique (grid p p q).toFinset (fun s => tabCoeff P s.changeCols)
      (fun s => -tabCoeff P s) ?_ t (List.mem_toFinset.mpr ht)
    intro A
    have g := h.swap A
    rw [h.expansion, reindex_grid _ Tab.changeCols Tab.changeCols_twice changeCols_grid,
      h.expansion] at g
    simp only [Tab.power_cols, (hp.mul hp).neg_one_pow, neg_mul, one_mul, sum_neg_distrib] at g ⊢
    exact g
  simpa only [tabCoeff, realCoeff, Complex.neg_re] using congrArg Complex.re e

end

/-- The Boolean selects transposition or column exchange. -/
structure Relation where
  tab : Tab
  transpose : Bool
  coeff : ℤ

def Relation.valid (r : Relation) : Bool := decide (r.tab.rows = margins 5 5 5 ∧
  r.tab.cols = margins 5 5 5)

def Relation.encode (r : Relation) : Packed :=
  Packed.term r.tab.number r.coeff +
  if r.transpose then Packed.term r.tab.flip.number (-r.coeff)
  else Packed.term r.tab.changeCols.number r.coeff

def relationCode (l : List Relation) : Packed := sumWith (·+·) 0 l Relation.encode

theorem relation_rep {l : List Relation} {w : ℕ → ℝ}
    (h : Shape 5 5 r P Q S) (hw : Coordinates 5 5 5 P w) (hl : l.all Relation.valid = true) :
    Packed.Represents w (relationCode l) 0 := by
  have hz : sumWith (·+·) 0 l (fun _ => (0:ℝ)) = 0 := by
    rw [sumWith_add]
    simp
  rw [← hz]
  refine Packed.sumWith_rep fun r hr => ?_
  have ht : r.tab ∈ grid 5 5 5 :=
    mem_tables.mpr (of_decide_eq_true ((List.all_eq_true.mp hl) r hr))
  unfold Relation.encode
  split
  · have a := (Packed.term_rep w r.tab.number r.coeff).add
      (Packed.term_rep w r.tab.flip.number (-r.coeff))
    rw [hw _ ht, hw _ (flip_grid ht), h.flip_coeff ht, Int.cast_neg, neg_mul,
      add_neg_cancel] at a
    exact a
  · have a := (Packed.term_rep w r.tab.number r.coeff).add
      (Packed.term_rep w r.tab.changeCols.number r.coeff)
    rw [hw _ ht, hw _ (changeCols_grid ht), h.cols_coeff (by decide) ht, mul_neg, add_neg_cancel] at a
    exact a

end B26.Color
