import CornerCode
import GramMatrix

/-!
# Pairings as products of integers

The pairing of two products of symmetric tensors is a triple sum over
tables. After clearing the factorials the three sums separate, and the
pairing is a product of three encoded polynomials. In the growing case
one more digit counts the particles that raise the last entry.
-/

namespace B26.Color
open Finset Polynomial

/-- Tables between two rows, weighted by the inverse factorials. -/
def symCode (p f h : ℕ) (u v : Row) : Packed :=
  sumWith (·+·) 0 (tables u v) fun x =>
    Packed.term (x.corner.place p f + h*x.w.c) ((u.fac*v.fac/x.fac : ℕ) : ℤ)

/-- The slot whose last entries grow, without its last entry. -/
def topCode (p f : ℕ) (u v : Row) : Packed :=
  sumWith (·+·) 0 (tables ⟨u.a,u.b,v.a+v.b⟩ ⟨v.a,v.b,u.a+u.b⟩) fun x =>
    Packed.term (x.corner.place p f)
      (((u.a.factorial*u.b.factorial)*(v.a.factorial*v.b.factorial)/x.dropFac : ℕ) : ℤ)

def fixCode (p f : ℕ) : Tab → Tab → Packed
  | ⟨a,b,c⟩, ⟨a',b',c'⟩ =>
    ((symCode p f 0 a a').mul (symCode p f 0 b b')).mul (symCode p f 0 c c')

def growCode (p f : ℕ) : Tab → Tab → Packed
  | ⟨a,b,c⟩, ⟨a',b',c'⟩ =>
    ((topCode p f a a').mul (symCode p f (box p f) b b')).mul (symCode p f (box p f) c c')

noncomputable section

def symPoly (p f h : ℕ) (u v : Row) : ℤ[X] :=
  sumWith (·+·) 0 (tables u v) fun x =>
    monomial (x.corner.place p f + h*x.w.c) ((u.fac*v.fac/x.fac : ℕ) : ℤ)

def topPoly (p f : ℕ) (u v : Row) : ℤ[X] :=
  sumWith (·+·) 0 (tables ⟨u.a,u.b,v.a+v.b⟩ ⟨v.a,v.b,u.a+u.b⟩) fun x =>
    monomial (x.corner.place p f)
      (((u.a.factorial*u.b.factorial)*(v.a.factorial*v.b.factorial)/x.dropFac : ℕ) : ℤ)

def fixPoly (p f : ℕ) (a b : Tab) : ℤ[X] :=
  symPoly p f 0 a.u b.u * symPoly p f 0 a.v b.v * symPoly p f 0 a.w b.w

def growPoly (p f : ℕ) (a b : Tab) : ℤ[X] :=
  topPoly p f a.u b.u * symPoly p f (box p f) a.v b.v * symPoly p f (box p f) a.w b.w

open Packed

lemma symCode_codes (p f h : ℕ) (u v : Row) : Codes (symCode p f h u v) (symPoly p f h u v) :=
  Codes.sum fun _ _ => Codes.term ..

lemma topCode_codes (p f : ℕ) (u v : Row) : Codes (topCode p f u v) (topPoly p f u v) :=
  Codes.sum fun _ _ => Codes.term ..

lemma fixCode_codes (p f : ℕ) (a b : Tab) : Codes (fixCode p f a b) (fixPoly p f a b) :=
  ((symCode_codes ..).mul (symCode_codes ..)).mul (symCode_codes ..)

lemma growCode_codes (p f : ℕ) (a b : Tab) : Codes (growCode p f a b) (growPoly p f a b) :=
  ((topCode_codes ..).mul (symCode_codes ..)).mul (symCode_codes ..)

/-- The tabulated numerators are integers. -/
lemma fac_dvd {u v : Row} {x : Tab} (h : x ∈ tables u v) : x.fac ∣ u.fac*v.fac := by
  have r := (mem_tables.mp h).1
  have a : u.a = x.u.a+x.u.b+x.u.c := (congrArg Row.a r).symm
  have b : u.b = x.v.a+x.v.b+x.v.c := (congrArg Row.b r).symm
  have c : u.c = x.w.a+x.w.b+x.w.c := (congrArg Row.c r).symm
  have t (i j k : ℕ) : i.factorial*j.factorial*k.factorial ∣ (i+j+k).factorial :=
    (mul_dvd_mul_right (Nat.factorial_mul_factorial_dvd_factorial_add i j) _).trans
      (Nat.factorial_mul_factorial_dvd_factorial_add (i+j) k)
  refine Dvd.dvd.mul_right ?_ _
  unfold Tab.fac Row.fac
  rw [a, b, c]
  exact mul_dvd_mul (mul_dvd_mul (t ..) (t ..)) (t ..)

lemma dropFac_dvd {u v : Row} {x : Tab}
    (h : x ∈ tables ⟨u.a,u.b,v.a+v.b⟩ ⟨v.a,v.b,u.a+u.b⟩) :
    x.dropFac ∣ (u.a.factorial*u.b.factorial)*(v.a.factorial*v.b.factorial) := by
  obtain ⟨r,c⟩ := mem_tables.mp h
  have a : u.a = x.u.a+x.u.b+x.u.c := (congrArg Row.a r).symm
  have b : u.b = x.v.a+x.v.b+x.v.c := (congrArg Row.b r).symm
  have c1 : x.u.a+x.v.a+x.w.a = v.a := congrArg Row.a c
  have c2 : x.u.b+x.v.b+x.w.b = v.b := congrArg Row.b c
  have t (i j k : ℕ) : i.factorial*j.factorial*k.factorial ∣ (i+j+k).factorial :=
    (mul_dvd_mul_right (Nat.factorial_mul_factorial_dvd_factorial_add i j) _).trans
      (Nat.factorial_mul_factorial_dvd_factorial_add (i+j) k)
  unfold Tab.dropFac Row.fac
  rw [a, b]
  exact mul_dvd_mul (mul_dvd_mul (t ..) (t ..))
    (mul_dvd_mul (Nat.factorial_dvd_factorial (by omega)) (Nat.factorial_dvd_factorial (by omega)))

/-- A product of three table sums, applied to weights. -/
lemma form_three {α β γ : Type} (w : ℕ → ℝ) (l : List α) (m : List β) (n : List γ)
    (i : α → ℕ) (j : β → ℕ) (k : γ → ℕ) (a : α → ℤ) (b : β → ℤ) (c : γ → ℤ) :
    form w (sumWith (·+·) 0 l (fun x => monomial (i x) (a x)) *
      sumWith (·+·) 0 m (fun y => monomial (j y) (b y)) *
      sumWith (·+·) 0 n (fun z => monomial (k z) (c z))) =
    sumWith (·+·) 0 l fun x => sumWith (·+·) 0 m fun y => sumWith (·+·) 0 n fun z =>
      (a x : ℝ) * b y * c z * w (i x + j y + k z) := by
  rw [mul_assoc, sumWith_mul, sumWith_mul, form_sum]
  congr 1
  funext x
  rw [form_sum]
  have e : (fun y => form w (monomial (i x) (a x) * sumWith (·+·) 0 n fun z =>
      monomial (j y) (b y) * monomial (k z) (c z))) =
      fun y => sumWith (·+·) 0 n fun z => (a x : ℝ) * b y * c z * w (i x + j y + k z) := by
    funext y
    have s : monomial (i x) (a x) * (sumWith (·+·) 0 n fun z =>
        monomial (j y) (b y) * monomial (k z) (c z)) =
        sumWith (·+·) 0 n fun z => monomial (i x + j y + k z) (a x * b y * c z) := by
      simp only [sumWith_add, ← List.sum_map_mul_left, monomial_mul_monomial, add_assoc, mul_assoc]
    rw [s, form_sum]
    simp only [form_monomial]
    push_cast
    rfl
  exact e ▸ rfl

end
end B26.Color
