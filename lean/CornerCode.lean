import DigitCode
import PivotCode

/-!
# Numbering tables by their corner

With fixed margins the first two entries of the first two rows determine
a table. Their number in mixed radix adds when tables are added, so
products of table sums become products of integers.
-/

namespace B26.Color
open Finset

/-- The first two entries of the first two rows. -/
structure Corner where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  deriving DecidableEq

def Corner.size (s : Corner) : ℕ := s.a+s.b+s.c+s.d

def Tab.corner (t : Tab) : Corner := ⟨t.u.a,t.u.b,t.v.a,t.v.b⟩

/-- Complete a corner to a table with the given margins. -/
def Corner.fill (p f m : ℕ) (s : Corner) : Tab :=
  ⟨⟨s.a,s.b,p-s.a-s.b⟩,⟨s.c,s.d,f-s.c-s.d⟩,
    ⟨p-s.a-s.c,f-s.b-s.d,m-(p-s.a-s.b)-(f-s.c-s.d)⟩⟩

/-- The conditions that do not depend on the last margin. -/
def Corner.inside (p f : ℕ) (s : Corner) : Bool :=
  (s.a+s.b).ble p && (s.c+s.d).ble f && (s.a+s.c).ble p && (s.b+s.d).ble f

def Corner.Fits (p f m : ℕ) (s : Corner) : Prop :=
  s.inside p f = true ∧ p+f ≤ m+s.size

instance (p f m : ℕ) (s : Corner) : Decidable (s.Fits p f m) := inferInstanceAs (Decidable (_ ∧ _))

lemma Corner.inside_iff {p f : ℕ} {s : Corner} : s.inside p f = true ↔
    s.a+s.b ≤ p ∧ s.c+s.d ≤ f ∧ s.a+s.c ≤ p ∧ s.b+s.d ≤ f := by
  simp [inside, and_assoc]

lemma mem_grid_iff {t : Tab} {p f m : ℕ} : t ∈ grid p f m ↔
    (t.u.a+t.u.b+t.u.c = p ∧ t.v.a+t.v.b+t.v.c = f ∧ t.w.a+t.w.b+t.w.c = m) ∧
    (t.u.a+t.v.a+t.w.a = p ∧ t.u.b+t.v.b+t.w.b = f ∧ t.u.c+t.v.c+t.w.c = m) := by
  rw [grid, mem_tables]
  constructor
  · rintro ⟨h,k⟩
    exact ⟨⟨congrArg Row.a h,congrArg Row.b h,congrArg Row.c h⟩,
      ⟨congrArg Row.a k,congrArg Row.b k,congrArg Row.c k⟩⟩
  · rintro ⟨⟨a,b,c⟩,⟨d,e,f⟩⟩
    exact ⟨Row.ext a b c, Row.ext d e f⟩

lemma Corner.fill_mem {p f m : ℕ} {s : Corner} (h : s.Fits p f m) : s.fill p f m ∈ grid p f m := by
  obtain ⟨h,k⟩ := h
  rw [inside_iff] at h
  unfold size at k
  rw [mem_grid_iff]
  simp only [fill]
  omega

@[simp] lemma Corner.fill_corner (p f m : ℕ) (s : Corner) : (s.fill p f m).corner = s := rfl

lemma Tab.corner_fits {p f m : ℕ} {t : Tab} (h : t ∈ grid p f m) : t.corner.Fits p f m := by
  rw [mem_grid_iff] at h
  refine ⟨Corner.inside_iff.mpr ?_, ?_⟩ <;> simp only [corner, Corner.size] <;> omega

lemma Tab.fill_corner {p f m : ℕ} {t : Tab} (h : t ∈ grid p f m) : t.corner.fill p f m = t := by
  rw [mem_grid_iff] at h
  refine Tab.ext (Row.ext rfl rfl ?_) (Row.ext rfl rfl ?_) (Row.ext ?_ ?_ ?_) <;>
    simp only [Corner.fill, corner] <;> omega

/-- The number of a corner in mixed radix. -/
def Corner.place (p f : ℕ) (s : Corner) : ℕ :=
  s.a + (p+1)*(s.b + (f+1)*(s.c + (f+1)*s.d))

def box (p f : ℕ) : ℕ := (p+1)*((f+1)*((f+1)*(f+1)))

def unplace (p f n : ℕ) : Corner :=
  ⟨n % (p+1), n/(p+1) % (f+1), n/(p+1)/(f+1) % (f+1), n/(p+1)/(f+1)/(f+1)⟩

lemma unplace_place {p f : ℕ} {s : Corner} (ha : s.a ≤ p) (hb : s.b ≤ f) (hc : s.c ≤ f) :
    unplace p f (s.place p f) = s := by
  have e {n x y : ℕ} (h : x < n) : (x+n*y) % n = x ∧ (x+n*y)/n = y := by
    constructor
    · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
    · rw [Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt h), Nat.div_eq_of_lt h, zero_add]
  have h1 := e (n := p+1) (x := s.a) (y := s.b + (f+1)*(s.c + (f+1)*s.d)) (by omega)
  have h2 := e (n := f+1) (x := s.b) (y := s.c + (f+1)*s.d) (by omega)
  have h3 := e (n := f+1) (x := s.c) (y := s.d) (by omega)
  unfold unplace Corner.place
  rw [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

lemma place_lt {p f : ℕ} {s : Corner} (ha : s.a ≤ p) (hb : s.b ≤ f) (hc : s.c ≤ f)
    (hd : s.d ≤ f) : s.place p f < box p f := by
  have e {n x y m : ℕ} (h : x < n) (k : y < m) : x+n*y < n*m := by
    calc
      x+n*y < n+n*y := by omega
      _ = n*(y+1) := by ring
      _ ≤ n*m := Nat.mul_le_mul_left _ k
  exact e (by omega) (e (by omega) (e (by omega) (by omega)))

lemma Corner.place_inj {p f : ℕ} {s t : Corner} (ha : s.a ≤ p) (hb : s.b ≤ f) (hc : s.c ≤ f)
    (ha' : t.a ≤ p) (hb' : t.b ≤ f) (hc' : t.c ≤ f) (h : s.place p f = t.place p f) : s = t := by
  rw [← unplace_place ha hb hc, h, unplace_place ha' hb' hc']

/-- Weights that depend on a corner and one further digit. -/
noncomputable def spread (p f : ℕ) (φ : Corner → ℕ → ℝ) (n : ℕ) : ℝ :=
  φ (unplace p f (n % box p f)) (n / box p f)

lemma spread_place {p f : ℕ} (φ : Corner → ℕ → ℝ) {s : Corner} (ha : s.a ≤ p) (hb : s.b ≤ f)
    (hc : s.c ≤ f) (hd : s.d ≤ f) (l : ℕ) :
    spread p f φ (s.place p f + box p f * l) = φ s l := by
  have h := place_lt ha hb hc hd
  unfold spread
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h, unplace_place ha hb hc,
    Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt h), Nat.div_eq_of_lt h, zero_add]

/-- The factorials of all entries except the last. -/
def Tab.dropFac (x : Tab) : ℕ := x.u.fac * x.v.fac * (x.w.a.factorial * x.w.b.factorial)

lemma Tab.fac_dropFac (x : Tab) : x.fac = x.dropFac * x.w.c.factorial := by
  simp only [fac, dropFac, Row.fac]
  ring

end B26.Color
