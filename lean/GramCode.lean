import IntegerEncoding
import Mathlib.Tactic.IntervalCases

/-!
# Checking blocks of symmetric tensor inequalities

Only the upper-left two-by-two subtable needs to be recorded once
the margins have been fixed. The size of the first row determines how
many possibilities there are for its part of this corner.
-/

namespace B26.Color
open Finset

def margins (p f d : ℕ) : Row := ⟨p,f,d⟩
def grid (p f d : ℕ) := tables (margins p f d) (margins p f d)

def Row.number (r : Row) := r.a + r.b*(2*r.size+3-r.b)/2
def Tab.number (t : Tab) := t.u.number + (t.u.size+1)*(t.u.size+2)/2*t.v.number

lemma Row.number_double (r : Row) : 2*(r.b*(2*r.size+3-r.b)/2) = r.b*(2*r.size+3-r.b) := by
  apply Nat.mul_div_cancel'
  have h : r.b ≤ r.size := by unfold size; omega
  rcases Nat.even_or_odd r.b with e|e
  · exact e.two_dvd.mul_right _
  · have o : Even (2*r.size+3-r.b) := by
      obtain ⟨k,hk⟩ := e
      exact ⟨r.size+1-k, by omega⟩
    exact o.two_dvd.mul_left _

lemma Row.number_bound (r : Row) : 2*r.number < (r.size+1)*(r.size+2) := by
  have h := r.number_double
  have e : r.b ≤ r.size := by unfold size; omega
  have g : r.a + r.b ≤ r.size := by unfold size; omega
  unfold number
  rw [mul_add, h]
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le e
  rw [show 2*r.size+3-r.b = r.b+2*k+3 by omega]
  have : r.a ≤ k := by omega
  rw [hk]
  nlinarith

lemma Row.number_eq {r s : Row} (e : r.size = s.size) (h : r.number = s.number) : r = s := by
  have key {r s : Row} (e : r.size = s.size) (h : r.number = s.number) : ¬ r.b < s.b := by
    intro lt
    have hr := r.number_double
    have hs := s.number_double
    unfold number at h
    have t : 2*r.a + r.b*(2*r.size+3-r.b) = 2*s.a + s.b*(2*s.size+3-s.b) := by omega
    have a1 : r.a + r.b ≤ r.size := by unfold size; omega
    have a2 : s.b ≤ s.size := by unfold size; omega
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_lt lt
    obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le a2
    rw [show 2*r.size+3-r.b = r.b+2*k+2*m+5 by omega,
      show 2*s.size+3-s.b = r.b+k+2*m+4 by omega, hk] at t
    have : r.a ≤ m+k+1 := by omega
    nlinarith
  have b : r.b = s.b := le_antisymm (not_lt.mp (key e.symm h.symm)) (not_lt.mp (key e h))
  have a : r.a = s.a := by
    unfold number at h
    rw [b, e] at h
    omega
  exact Row.ext a b (by unfold size at e; omega)

lemma Tab.corner_unique {t u : Tab} {p f d : ℕ}
    (ht : t ∈ grid p f d) (hu : u ∈ grid p f d)
    (h₀ : t.u.a = u.u.a) (h₁ : t.u.b = u.u.b)
    (h₂ : t.v.a = u.v.a) (h₃ : t.v.b = u.v.b) : t = u := by
  obtain ⟨rt,ct⟩ := mem_tables.mp ht
  obtain ⟨ru,cu⟩ := mem_tables.mp hu
  have e : t.u.size = u.u.size := congrArg Row.a (rt.trans ru.symm)
  have f : t.v.size = u.v.size := congrArg Row.b (rt.trans ru.symm)
  unfold Row.size at e f
  have a : t.u = u.u := Row.ext h₀ h₁ (by omega)
  have b : t.v = u.v := Row.ext h₂ h₃ (by omega)
  refine Tab.ext a b ?_
  rw [← ((Tab.cols_eq ..).mp ct).2.2, ← ((Tab.cols_eq ..).mp cu).2.2, a,b]

lemma Tab.number_inj {t u : Tab} {p f d : ℕ} (ht : t ∈ grid p f d) (hu : u ∈ grid p f d)
    (h : t.number = u.number) : t = u := by
  have rt := (mem_tables.mp ht).1
  have ru := (mem_tables.mp hu).1
  have et : t.u.size = p := congrArg Row.a rt
  have eu : u.u.size = p := congrArg Row.a ru
  have ev : t.v.size = u.v.size := congrArg Row.b (rt.trans ru.symm)
  have bt := Row.number_bound t.u
  have bu := Row.number_bound u.u
  rw [et] at bt
  rw [eu] at bu
  unfold Tab.number at h
  rw [et, eu] at h
  have two : 2*((p+1)*(p+2)/2) = (p+1)*(p+2) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self (p+1)).two_dvd
  have lt : t.u.number < (p+1)*(p+2)/2 := by omega
  have lu : u.u.number < (p+1)*(p+2)/2 := by omega
  have m : t.u.number = u.u.number := by
    have h' := congrArg (· % ((p+1)*(p+2)/2)) h
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lt, Nat.mod_eq_of_lt lu] using h'
  have e := Row.number_eq (et.trans eu.symm) m
  have f := Row.number_eq ev (Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt lt) (by omega))
  exact corner_unique ht hu (congrArg Row.a e) (congrArg Row.b e)
    (congrArg Row.a f) (congrArg Row.b f)

def Coordinates (p f d : ℕ) (P : Poly Three) (w : ℕ → ℝ) : Prop :=
  ∀ t ∈ grid p f d, w t.number = realCoeff P t

theorem coordinates_exist (p f d : ℕ) (P : Poly Three) : ∃ w, Coordinates p f d P w := by
  classical
  let w : ℕ → ℝ := fun n =>
    ∑ u ∈ (grid p f d).toFinset, if u.number = n then realCoeff P u else 0
  refine ⟨w, fun t ht => ?_⟩
  unfold w
  rw [sum_eq_single_of_mem t (List.mem_toFinset.mpr ht),if_pos rfl]
  intro u hu e
  exact if_neg fun hu' => e (Tab.number_inj (List.mem_toFinset.mp hu) ht hu')

structure GramTest where
  weight : ℕ
  slots : Row
  vec : TestVec

def GramTest.valid (f d : ℕ) (a : GramTest) : Bool :=
  a.vec.all fun v => decide (v.1.rows = a.slots ∧ v.1.cols = margins 5 f d)

def GramTest.encode (a : GramTest) : Packed :=
  gramWith (·+·) 0 (fun t z => Packed.term t.number (↑a.weight * z)) a.vec

def blockCheck (f d : ℕ) (l : List GramTest) (r : Packed) : Bool :=
  (l.all (GramTest.valid f d)) && decide (sumWith (·+·) 0 l GramTest.encode = r)

lemma entry_mem_grid {p f d : ℕ} {b c x y z : Tab}
    (hb : b.cols = margins p f d) (hc : c.cols = margins p f d)
    (hx : x ∈ tables b.u c.u) (hy : y ∈ tables b.v c.v) (hz : z ∈ tables b.w c.w) :
    x+y+z ∈ grid p f d := by
  obtain ⟨rx,cx⟩ := mem_tables.mp hx
  obtain ⟨ry,cy⟩ := mem_tables.mp hy
  obtain ⟨rz,cz⟩ := mem_tables.mp hz
  rw [grid, mem_tables]
  simp only [Tab.rows_add, Tab.cols_add, rx, ry, rz, cx, cy, cz]
  exact ⟨hb,hc⟩

def PositiveCode (w : ℕ → ℝ) (p : Packed) : Prop :=
  ∃ x : ℝ, 0 ≤ x ∧ Packed.Represents w p x

variable {P : Poly Three} {f d : ℕ} {w : ℕ → ℝ}

lemma GramTest.positive (hp : Positive P) (hw : Coordinates 5 f d P w)
    {a : GramTest} (h : a.valid f d = true) : PositiveCode w a.encode := by
  have ha : ∀ i ∈ a.vec, i.1.rows = a.slots ∧ i.1.cols = margins 5 f d := by
    simpa [valid, List.all_eq_true] using h
  have nn := gram_nonneg hp a.slots a.vec (fun i hi => (ha i hi).1)
  refine ⟨_,mul_nonneg (Nat.cast_nonneg a.weight) nn,?_⟩
  unfold encode gramWith
  have distribute {α : Type} (l : List α) (g : α → ℝ) :
      (a.weight : ℝ) * sumWith (·+·) 0 l g =
        sumWith (·+·) 0 l (fun i => (a.weight : ℝ) * g i) := by
    induction l <;> simp_all only [sumWith, mul_zero, mul_add]
  rw [distribute]
  refine Packed.sumWith_rep fun i hi => ?_
  rw [distribute]
  refine Packed.sumWith_rep fun j hj => ?_
  rw [distribute]
  refine Packed.sumWith_rep fun x hx => ?_
  rw [distribute]
  refine Packed.sumWith_rep fun y hy => ?_
  rw [distribute]
  refine Packed.sumWith_rep fun z hz => ?_
  dsimp only
  rw [← hw _ (entry_mem_grid (ha i hi).2 (ha j hj).2 hx hy hz)]
  convert Packed.term_rep w (x+y+z).number
    ((a.weight : ℤ) * (i.2 * j.2 * (mixN x y z : ℤ))) using 1
  simp only [Int.cast_mul, Int.cast_natCast, mul_assoc]

lemma PositiveCode.add {a b : Packed} (h : PositiveCode w a) (k : PositiveCode w b) :
    PositiveCode w (a+b) := by
  obtain ⟨x,hx,ex⟩ := h
  obtain ⟨y,hy,ey⟩ := k
  exact ⟨_,add_nonneg hx hy,ex.add ey⟩

lemma PositiveCode.sum {α : Type} {l : List α} {g : α → Packed}
    (h : ∀ i ∈ l, PositiveCode w (g i)) :
    PositiveCode w (sumWith (·+·) 0 l g) := by
  induction l with
  | nil => exact ⟨0,le_rfl,Packed.zero_rep _⟩
  | cons i l ih =>
    exact (h i List.mem_cons_self).add (ih fun j hj => h j (List.mem_cons_of_mem i hj))

theorem block_nonneg (hp : Positive P) (hw : Coordinates 5 f d P w)
    {l : List GramTest} {r : Packed} (h : blockCheck f d l r = true) :
    PositiveCode w r := by
  simp only [blockCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  rw [← h.2]
  exact PositiveCode.sum fun i hi => GramTest.positive hp hw (h.1 i hi)

end B26.Color
