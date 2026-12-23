import Corner
import TableRelations

/-!
# Applying a polynomial test after particle–hole complementation

A table with given margins is recorded by its first two rows and columns.
The list of coefficients for each complemented test is checked in both
sets of coordinates. The formula from Corner.lean connects the two.
-/
namespace B26.Color
open Finset

def arrayCode (l : TestVec) : Packed :=
  sumWith (·+·) 0 l (fun x => Packed.term x.1.number x.2)

def validArray (f d : ℕ) (l : TestVec) : Bool :=
  l.all fun x => decide (x.1.rows = margins 5 f d ∧ x.1.cols = margins 5 f d)

def agrees (p q : Packed) : Bool :=
  decide (p.code = q.code) && decide (p.bound + q.bound < Packed.base)

def transferTerm (g : Tab → Tab) (s : Tab) (z : ℤ) (t : Tab) : Packed :=
  let u := g t
  if u.u.a < s.u.a then 0
  else if u.u.b < s.u.b then 0
  else if u.v.a < s.v.a then 0
  else if u.v.b < s.v.b then 0
  else Packed.term t.number (z * (-1)^s.cornerSize * (u.binom s : ℤ))

def transferCode (q : ℕ) (g : Tab → Tab) (l : TestVec) : Packed :=
  sumWith (·+·) 0 l fun x =>
    sumWith (·+·) 0 (grid 5 5 q) (transferTerm g x.1 x.2)

variable {P Q S : Poly Three} {w : ℕ → ℝ} {l : TestVec} {f d q r m : ℕ}

theorem array_nonneg {p : Packed} (hw : Coordinates 5 f d P w)
    (hp : PositiveCode w p) (hv : validArray f d l = true) (he : agrees p (arrayCode l) = true) :
    0 ≤ sumWith (·+·) 0 l (fun x => (x.2 : ℝ) * realCoeff P x.1) := by
  obtain ⟨x,hx,e⟩ := hp
  have a : Packed.Represents w (arrayCode l)
      (sumWith (·+·) 0 l fun y => (y.2 : ℝ) * realCoeff P y.1) := by
    refine Packed.sumWith_rep fun i hi => ?_
    have ht : i.1 ∈ grid 5 f d :=
      mem_tables.mpr (of_decide_eq_true ((List.all_eq_true.mp hv) i hi))
    rw [← hw _ ht]
    exact Packed.term_rep ..
  simp only [agrees, Bool.and_eq_true, decide_eq_true_eq] at he
  exact hx.trans (le_of_eq (e.eq a he.1 he.2))

lemma term_rep_zero (w : ℕ → ℝ) (i : ℕ) (z : ℤ) (h : z = 0) :
    Packed.Represents w 0 ((z : ℝ) * w i) := by
  subst z
  rw [Int.cast_zero, zero_mul]
  exact Packed.zero_rep _

lemma transferTerm_rep (w : ℕ → ℝ) (g : Tab → Tab) (s : Tab) (z : ℤ) (t : Tab) :
    Packed.Represents w (transferTerm g s z t)
      (((z * (-1)^s.cornerSize * ((g t).binom s : ℤ) : ℤ) : ℝ) * w t.number) := by
  unfold transferTerm
  dsimp only
  split
  next h => exact term_rep_zero _ _ _ (by simp [Tab.binom, Nat.choose_eq_zero_of_lt h])
  split
  next h => exact term_rep_zero _ _ _ (by simp [Tab.binom, Nat.choose_eq_zero_of_lt h])
  split
  next h => exact term_rep_zero _ _ _ (by simp [Tab.binom, Nat.choose_eq_zero_of_lt h])
  split
  next h => exact term_rep_zero _ _ _ (by simp [Tab.binom, Nat.choose_eq_zero_of_lt h])
  exact Packed.term_rep ..

def Transferred (p q f m : ℕ) (P Q : Poly Three) (g : Tab → Tab) : Prop :=
  ∀ s ∈ grid p f m, realCoeff Q s = (-1:ℝ)^s.cornerSize *
    ∑ t ∈ (grid p p q).toFinset, ((g t).binom s : ℝ) * realCoeff P t

lemma transfer_rep {g : Tab → Tab} (hw : Coordinates 5 5 q P w)
    (h : Transferred 5 q f m P Q g) (hv : validArray f m l = true) :
    Packed.Represents w (transferCode q g l)
      (sumWith (·+·) 0 l fun x => (x.2 : ℝ) * realCoeff Q x.1) := by
  refine Packed.sumWith_rep fun i hi => ?_
  have ht : i.1 ∈ grid 5 f m :=
    mem_tables.mpr (of_decide_eq_true ((List.all_eq_true.mp hv) i hi))
  rw [h _ ht, ← mul_assoc, mul_sum, List.sum_toFinset _ (show (grid 5 5 q).Nodup from tables_nodup ..)]
  rw [← sumWith_add]
  refine Packed.sumWith_rep fun t hmem => ?_
  have e := transferTerm_rep w g i.1 i.2 t
  rw [hw _ hmem] at e
  simpa only [Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_neg, Int.cast_one,
    mul_assoc] using e

lemma Shape.transferQ (h : Shape p q r P Q S) (hp : Odd p) :
    Transferred p q p (p+r) P Q id := by
  intro t ht
  refine pivot_extract hp hp h.weightQ id ?_ ?_ ht
  · intro u hu
    have e := (mem_tables.mp hu).2
    exact ⟨congrArg Row.a e, congrArg Row.b e⟩
  · intro A hA
    rw [← h.crossQ A hA]
    exact h.expansion _

lemma Shape.transferS (h : Shape p q r P Q S) (hp : Odd p) (hq : Odd q) :
    Transferred p q q (q+r) P S Tab.rot := by
  intro t ht
  refine pivot_extract hp hq h.weightS Tab.rot ?_ ?_ ht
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

theorem transferred_positive {p : Packed} {g : Tab → Tab} (hw : Coordinates 5 5 q P w)
    (h : Transferred 5 q f m P Q g) (hp : ∀ u, Coordinates 5 f m Q u → PositiveCode u p)
    (hv : validArray f m l = true) (he : agrees p (arrayCode l) = true) :
    PositiveCode w (transferCode q g l) := by
  obtain ⟨u,hu⟩ := coordinates_exist 5 f m Q
  exact ⟨_,array_nonneg hu (hp u hu) hv he, transfer_rep hw h hv⟩

end B26.Color
