import GramMatrix

/-!
# Identities that are polynomial in the number of orbitals

The coefficients of the certificate are integer polynomials in one
parameter t. A second large power of two is substituted for t, by
giving the coefficient of t^d in position n the place n+756d. One integer
comparison then proves an identity for every value of t.
-/

namespace B26.Color
open Finset

/-- Coefficients of a polynomial in the size parameter, lowest first. -/
abbrev Coef := List ℤ

namespace Coef

def at' (t : ℝ) : Coef → ℝ
  | [] => 0
  | a::l => (a : ℝ) + t * at' t l

def plus : Coef → Coef → Coef
  | [], q => q
  | p, [] => p
  | a::p, b::q => (a+b) :: plus p q

def smul (z : ℤ) (p : Coef) : Coef := p.map (z * ·)

def times : Coef → Coef → Coef
  | [], _ => []
  | a::p, q => plus (smul a q) (0 :: times p q)

/-- Equality of polynomials, ignoring trailing zeros. -/
def same : Coef → Coef → Bool
  | [], q => q.all (· == 0)
  | p, [] => p.all (· == 0)
  | a::p, b::q => a == b && same p q

variable (t : ℝ)

@[simp] lemma at_nil : at' t [] = 0 := rfl
@[simp] lemma at_cons (a : ℤ) (l : Coef) : at' t (a::l) = (a:ℝ) + t * at' t l := rfl

lemma at_plus (p q : Coef) : at' t (plus p q) = at' t p + at' t q := by
  induction p, q using plus.induct with
  | case1 q => simp [plus]
  | case2 p h => cases p <;> simp_all [plus]
  | case3 a p b q ih => simp [plus, ih]; ring

lemma at_smul (z : ℤ) (p : Coef) : at' t (smul z p) = (z:ℝ) * at' t p := by
  induction p with
  | nil => simp [smul]
  | cons a p ih =>
    simp only [smul, List.map_cons, at_cons, Int.cast_mul] at ih ⊢
    rw [ih]; ring

lemma at_times (p q : Coef) : at' t (times p q) = at' t p * at' t q := by
  induction p with
  | nil => simp [times]
  | cons a p ih => simp [times, at_plus, at_smul, ih]; ring

lemma at_zero {p : Coef} (h : p.all (· == 0) = true) : at' t p = 0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, ih h.2]

lemma at_same {p q : Coef} (h : same p q = true) : at' t p = at' t q := by
  induction p, q using same.induct with
  | case1 q => rw [at_nil, at_zero t (by simpa [same] using h)]
  | case2 p hp => cases p <;> simp_all [same, at_zero]
  | case3 a p b q ih =>
    simp only [same, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, ih h.2]

lemma at_sum {α : Type} (l : List α) (f : α → Coef) :
    at' t (sumWith plus [] l f) = sumWith (·+·) 0 l (fun i => at' t (f i)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [sumWith, at_plus, ih]

lemma at_nonneg {t : ℝ} (ht : 0 ≤ t) {p : Coef} (h : p.all (fun z => decide (0 ≤ z)) = true) :
    0 ≤ at' t p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    have := ih h.2
    have ha : (0:ℝ) ≤ a := by exact_mod_cast h.1
    rw [at_cons]
    positivity

end Coef

namespace Packed

def shift (p : Packed) : Packed := ⟨p.code * ((2:ℕ)^(bits*756) : ℕ), p.bound⟩
def zmul (a : ℤ) (p : Packed) : Packed := ⟨a * p.code, a.natAbs * p.bound⟩

/-- Multiply a linear form by a polynomial in the size parameter. -/
def scale : Coef → Packed → Packed
  | [], _ => 0
  | a::l, p => zmul a p + shift (scale l p)

/-- The weights in places n and n+756 differ by the factor t. -/
def Steps (t : ℝ) (w : ℕ → ℝ) : Prop := ∀ n, w (n+756) = t * w n

lemma steps_exist (t : ℝ) (f : ℕ → ℝ) : ∃ w, Steps t w ∧ ∀ n < 756, w n = f n := by
  refine ⟨fun n => t^(n/756) * f (n%756), fun n => ?_, fun n hn => ?_⟩
  · dsimp only
    rw [show (n+756)/756 = n/756+1 by omega, show (n+756)%756 = n%756 by omega, pow_succ]
    ring
  · dsimp only
    rw [Nat.div_eq_of_lt hn, Nat.mod_eq_of_lt hn, pow_zero, one_mul]

variable {w : ℕ → ℝ} {p : Packed} {x t : ℝ}

set_option exponentiation.threshold 500000 in
lemma Represents.shift (hw : Steps t w) (h : Represents w p x) :
    Represents w p.shift (t * x) := by
  obtain ⟨f,a,b,c⟩ := h
  have inj : Function.Injective (fun n : ℕ => n+756) := fun _ _ h => Nat.add_right_cancel h
  refine ⟨f.mapDomain (fun n => n+756),?_,?_,fun i => ?_⟩
  · rw [Finsupp.sum_mapDomain_index_inj inj]
    change _ = p.code * (((2:ℕ)^(bits*756) : ℕ) : ℤ)
    rw [← a, Finsupp.sum, Finsupp.sum, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [pow_add, ← mul_assoc, pow_mul, Nat.cast_pow]
    rfl
  · rw [Finsupp.sum_mapDomain_index_inj inj, ← b, Finsupp.sum, Finsupp.sum, mul_sum]
    exact sum_congr rfl fun i _ => by rw [hw i]; ring
  · by_cases hi : ∃ j, j+756 = i
    · obtain ⟨j,rfl⟩ := hi
      rw [Finsupp.mapDomain_apply inj]
      exact c j
    · rw [Finsupp.mapDomain_of_notMem_range _ _ (by simpa using hi)]
      exact Nat.zero_le _

lemma Represents.zmul (a : ℤ) (h : Represents w p x) :
    Represents w (p.zmul a) ((a:ℝ) * x) := by
  obtain ⟨f,b,c,d⟩ := h
  refine ⟨a • f,?_,?_,fun i => ?_⟩
  · rw [Finsupp.sum_smul_index (fun _ => zero_mul _)]
    change _ = a * p.code
    rw [← b, Finsupp.sum, Finsupp.sum, mul_sum]
    exact sum_congr rfl fun _ _ => mul_assoc ..
  · rw [Finsupp.sum_smul_index (fun _ => by rw [Int.cast_zero, zero_mul]), ← c, Finsupp.sum,
      Finsupp.sum, mul_sum]
    exact sum_congr rfl fun _ _ => by push_cast; ring
  · change (a * f i).natAbs ≤ a.natAbs * p.bound
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul_left _ (d i)

lemma Represents.scale (hw : Steps t w) (l : Coef) (h : Represents w p x) :
    Represents w (scale l p) (Coef.at' t l * x) := by
  induction l with
  | nil =>
    rw [Coef.at_nil, zero_mul]
    exact zero_rep w
  | cons a l ih =>
    have e := (h.zmul a).add (ih.shift hw)
    rwa [show (a:ℝ) * x + t * (Coef.at' t l * x) = Coef.at' t (a::l) * x by
      rw [Coef.at_cons]; ring] at e

end Packed

/-- A multinomial coefficient. It is one when two entries vanish. -/
def tri (a b c : ℕ) : ℕ :=
  bif (b+c).beq 0 then 1 else bif (a+c).beq 0 then 1 else bif (a+b).beq 0 then 1
  else (a+b+c).factorial / (a.factorial * b.factorial * c.factorial)

def Row.tri (x y z : Row) : ℕ :=
  Color.tri x.a y.a z.a * Color.tri x.b y.b z.b * Color.tri x.c y.c z.c

/-- The same number as `mixN`, one cell at a time. -/
def mixT (x y z : Tab) : ℕ := x.u.tri y.u z.u * x.v.tri y.v z.v * x.w.tri y.w z.w

lemma tri_mul (a b c : ℕ) :
    tri a b c * (a.factorial * b.factorial * c.factorial) = (a+b+c).factorial := by
  have h : (a+b+c).factorial / (a.factorial * b.factorial * c.factorial) *
      (a.factorial * b.factorial * c.factorial) = (a+b+c).factorial :=
    Nat.div_mul_cancel ((mul_dvd_mul_right (Nat.factorial_mul_factorial_dvd_factorial_add a b) _).trans
      (Nat.factorial_mul_factorial_dvd_factorial_add (a+b) c))
  unfold tri
  cases h1 : (b+c).beq 0
  · cases h2 : (a+c).beq 0
    · cases h3 : (a+b).beq 0
      · exact h
      · obtain ⟨rfl,rfl⟩ : a = 0 ∧ b = 0 := by have := Nat.eq_of_beq_eq_true h3; omega
        simp
    · obtain ⟨rfl,rfl⟩ : a = 0 ∧ c = 0 := by have := Nat.eq_of_beq_eq_true h2; omega
      simp
  · obtain ⟨rfl,rfl⟩ : b = 0 ∧ c = 0 := by have := Nat.eq_of_beq_eq_true h1; omega
    simp

lemma mixT_eq (x y z : Tab) : mixT x y z = mixN x y z := by
  have p : 0 < x.fac * y.fac * z.fac := by
    simp only [Tab.fac_weight]
    exact Nat.mul_pos (Nat.mul_pos (weight_pos _) (weight_pos _)) (weight_pos _)
  apply Nat.eq_of_mul_eq_mul_right p
  have e : mixN x y z * (x.fac * y.fac * z.fac) = (x+y+z).fac := by
    simpa only [Tab.fac_weight] using mixN_mul x y z
  rw [e]
  change _ = (((x.u.a+y.u.a+z.u.a).factorial * (x.u.b+y.u.b+z.u.b).factorial *
    (x.u.c+y.u.c+z.u.c).factorial) * ((x.v.a+y.v.a+z.v.a).factorial *
    (x.v.b+y.v.b+z.v.b).factorial * (x.v.c+y.v.c+z.v.c).factorial) *
    ((x.w.a+y.w.a+z.w.a).factorial * (x.w.b+y.w.b+z.w.b).factorial *
    (x.w.c+y.w.c+z.w.c).factorial))
  simp only [← tri_mul, mixT, Row.tri, Tab.fac, Row.fac]
  ring

/-- The pairing of two tests as an integer, all cells constant. -/
def fixedPair (a b : Tab) : Packed :=
  sumWith (·+·) 0 (tables a.u b.u) fun x =>
    sumWith (·+·) 0 (tables a.v b.v) fun y =>
      sumWith (·+·) 0 (tables a.w b.w) fun z =>
        Packed.term (x+y+z).number (mixT x y z : ℤ)

lemma fixedPair_rep {P : Poly Three} {w : ℕ → ℝ} {f d : ℕ} (hw : Coordinates 5 f d P w)
    {a b : Tab} (ha : a.cols = margins 5 f d) (hb : b.cols = margins 5 f d) :
    Packed.Represents w (fixedPair a b) (gramPair P a b) := by
  refine Packed.sumWith_rep fun x hx => Packed.sumWith_rep fun y hy =>
    Packed.sumWith_rep fun z hz => ?_
  rw [← hw _ (entry_mem_grid ha hb hx hy hz), mixT_eq]
  exact_mod_cast Packed.term_rep w (x+y+z).number (mixN x y z : ℤ)

/-- One positive matrix for a fixed parity of the power of t. -/
structure Block where
  y : List (List ℤ)
  l : List (List ℤ)
  u : List (List Coef)
  z : List (List Coef)

structure Test where
  slots : Row
  tabs : List Tab
  even : Block
  odd : Block

def cell {α : Type} (z : α) (m : List (List α)) (i j : ℕ) : α := (m.getD i []).getD j z

namespace Block

def rem (b : Block) (i j : ℕ) : ℤ :=
  cell 0 b.y i j - sumWith (·+·) 0 (List.range b.y.length)
    fun k => cell 0 b.l i k * cell 0 b.l j k

/-- The facts about integer matrices that make the block positive. -/
def valid (n : ℕ) (b : Block) : Bool :=
  let r := List.range b.y.length
  (r.all fun i => r.all fun j => decide (cell 0 b.y i j = cell 0 b.y j i)) &&
  (r.all fun i => decide
    (sumWith (·+·) 0 r (fun j => ((b.rem i j).natAbs : ℤ)) ≤ 2 * b.rem i i)) &&
  (r.all fun k => (List.range n).all fun j =>
    Coef.same (cell [] b.z k j) (sumWith Coef.plus [] r fun l =>
      Coef.smul (cell 0 b.y k l) (cell [] b.u l j)))

def coef (b : Block) (i j : ℕ) : Coef :=
  sumWith Coef.plus [] (List.range b.y.length) fun k =>
    Coef.times (cell [] b.u k i) (cell [] b.z k j)

noncomputable section

theorem nonneg {b : Block} {n : ℕ} (h : b.valid n = true) {V : ℕ → ℕ → ℝ}
    (hV : FormNonneg n V) (t : ℝ) :
    0 ≤ ∑ i ∈ range n, ∑ j ∈ range n, Coef.at' t (b.coef i j) * V i j := by
  simp only [valid, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  obtain ⟨⟨hs,hd⟩,hz⟩ := h
  have k := certified_nonneg (n := n) (m := b.y.length)
    (fun i j => ((cell 0 b.y i j : ℤ) : ℝ)) (fun i j => ((cell 0 b.l i j : ℤ) : ℝ))
    (fun i j => Coef.at' t (cell [] b.u i j)) (fun i j => Coef.at' t (cell [] b.z i j))
    (fun i hi j hj => by exact_mod_cast hs i hi j hj)
    (fun i hi => by
      have e := hd i hi
      simp only [rem, sumWith_range, Int.natCast_natAbs] at e
      exact_mod_cast e)
    (fun k hk j hj => by
      rw [Coef.at_same t (hz k hk j hj), Coef.at_sum, sumWith_range]
      exact sum_congr rfl fun _ _ => Coef.at_smul ..) hV
  refine k.trans (le_of_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_))
  rw [coef, Coef.at_sum, sumWith_range]
  congr 1
  exact sum_congr rfl fun _ _ => (Coef.at_times ..).symm

end
end Block

namespace Test

def tab (a : Test) (i : ℕ) : Tab := a.tabs.getD i 0

def coef (a : Test) (i j : ℕ) : Coef := Coef.plus (a.even.coef i j) (0 :: a.odd.coef i j)

def valid (a : Test) : Bool := a.even.valid a.tabs.length && a.odd.valid a.tabs.length

/-- The pairs of one row. Each unordered pair of tests is only evaluated once. -/
def row (f : Tab → Tab → Packed) (a : Test) (i : ℕ) : Packed :=
  sumWith (·+·) 0 (List.range (i+1)) fun j =>
    Packed.scale (bif i.beq j then a.coef i i else Coef.plus (a.coef i j) (a.coef j i))
      (f (a.tab i) (a.tab j))

def encode (f : Tab → Tab → Packed) (a : Test) : Packed :=
  sumWith (·+·) 0 (List.range a.tabs.length) (a.row f)

lemma tab_mem {a : Test} {i : ℕ} (hi : i < a.tabs.length) : a.tab i ∈ a.tabs := by
  have e : a.tabs.getD i 0 = a.tabs[i] := by simp [List.getD, hi]
  rw [tab, e]
  exact List.getElem_mem hi

lemma sum_half (n : ℕ) (f : ℕ → ℕ → ℝ) : ∑ i ∈ range n, ∑ j ∈ range n, f i j =
    ∑ i ∈ range n, ∑ j ∈ range (i+1), if i = j then f i i else f i j + f j i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ (fun i => ∑ j ∈ range (n+1), f i j),
      sum_range_succ (fun i => ∑ j ∈ range (i+1), if i = j then f i i else f i j + f j i), ← ih,
      sum_range_succ (fun j => f n j), sum_range_succ (fun j => if n = j then f n n else _),
      if_pos rfl]
    have e : ∑ i ∈ range n, ∑ j ∈ range (n+1), f i j =
        ∑ i ∈ range n, ∑ j ∈ range n, f i j + ∑ i ∈ range n, f i n := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => sum_range_succ ..
    have g : ∑ j ∈ range n, (if n = j then f n n else f n j + f j n) =
        ∑ j ∈ range n, f n j + ∑ j ∈ range n, f j n := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun j hj => if_neg (by have := mem_range.mp hj; omega)
    rw [e, g]
    ring

/-- The rows of a positive test have real values with a nonnegative sum. -/
theorem rows {a : Test} (h : a.valid = true) {t : ℝ} (ht : 0 ≤ t) {w : ℕ → ℝ}
    (hw : Packed.Steps t w) {f : Tab → Tab → Packed} {V : Tab → Tab → ℝ}
    (hV : FormNonneg a.tabs.length fun i j => V (a.tab i) (a.tab j))
    (hs : ∀ u ∈ a.tabs, ∀ v ∈ a.tabs, V u v = V v u)
    (hr : ∀ u ∈ a.tabs, ∀ v ∈ a.tabs, Packed.Represents w (f u v) (V u v)) :
    ∃ r : ℕ → ℝ, 0 ≤ ∑ i ∈ range a.tabs.length, r i ∧
      ∀ i < a.tabs.length, Packed.Represents w (a.row f i) (r i) := by
  simp only [valid, Bool.and_eq_true] at h
  have p := Block.nonneg h.1 hV t
  have q := mul_nonneg ht (Block.nonneg h.2 hV t)
  refine ⟨fun i => sumWith (·+·) 0 (List.range (i+1)) fun j =>
    Coef.at' t (bif i.beq j then a.coef i i else Coef.plus (a.coef i j) (a.coef j i)) *
      V (a.tab i) (a.tab j), ?_, fun i hi => Packed.sumWith_rep fun j hj =>
    (hr _ (tab_mem hi) _ (tab_mem
      (by have := List.mem_range.mp hj; omega))).scale hw _⟩
  have e : (∑ i ∈ range a.tabs.length, ∑ j ∈ range a.tabs.length,
      Coef.at' t (a.even.coef i j) * V (a.tab i) (a.tab j)) +
      t * (∑ i ∈ range a.tabs.length, ∑ j ∈ range a.tabs.length,
        Coef.at' t (a.odd.coef i j) * V (a.tab i) (a.tab j)) =
      ∑ i ∈ range a.tabs.length,
        sumWith (·+·) 0 (List.range (i+1)) fun j =>
          Coef.at' t (bif i.beq j then a.coef i i else Coef.plus (a.coef i j) (a.coef j i)) *
            V (a.tab i) (a.tab j) := by
    simp only [sumWith_range]
    rw [mul_sum, ← sum_add_distrib]
    simp only [mul_sum, ← sum_add_distrib]
    rw [sum_half]
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    have hi := mem_range.mp hi
    have hj := mem_range.mp hj
    have c (i j : ℕ) : Coef.at' t (a.coef i j) =
        Coef.at' t (a.even.coef i j) + t * Coef.at' t (a.odd.coef i j) := by
      rw [coef, Coef.at_plus, Coef.at_cons]
      push_cast
      ring
    by_cases e : i = j
    · subst j
      rw [if_pos rfl, show i.beq i = true from Nat.beq_refl i, cond_true, c]
      ring
    · rw [if_neg e, show i.beq j = false from by
          cases h : i.beq j
          · rfl
          · exact (e (Nat.eq_of_beq_eq_true h)).elim, cond_false, Coef.at_plus, c, c,
        hs _ (tab_mem (show j < a.tabs.length by omega)) _ (tab_mem hi)]
      ring
  rw [← e]
  exact add_nonneg p q

lemma positive {a : Test} {w : ℕ → ℝ} {f : Tab → Tab → Packed}
    (h : ∃ r : ℕ → ℝ, 0 ≤ ∑ i ∈ range a.tabs.length, r i ∧
      ∀ i < a.tabs.length, Packed.Represents w (a.row f i) (r i)) :
    PositiveCode w (a.encode f) := by
  obtain ⟨r,p,e⟩ := h
  refine ⟨_,p,?_⟩
  rw [← sumWith_range]
  exact Packed.sumWith_rep fun i hi => e i (List.mem_range.mp hi)

end Test

/-- A list of tables with coefficients polynomial in t. -/
abbrev Combination := List (Tab × Coef)

def Combination.encode (l : Combination) : Packed :=
  sumWith (·+·) 0 l fun s => Packed.scale s.2 (Packed.term s.1.number 1)

end B26.Color
