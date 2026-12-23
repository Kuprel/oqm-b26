import PackedTest

/-!
# Sums of pairings with certificate coefficients

The coefficient of each pair of tests is a digit of a row of a matrix
product. The powers of the size are kept apart. The rows of all tests
can be distributed over several independent computations.
-/

namespace B26.Color
open Finset Polynomial Packed

namespace Square

def uRow (K n : ℕ) (b : Square) (l : ℕ) : Packed :=
  sumWith (·+·) 0 (List.range n) fun j => sumWith (·+·) 0 (List.range b.J) fun e =>
    Packed.term (K*j+e) (b.uCell l j e)

def zRow (K n : ℕ) (b : Square) (k : ℕ) : Packed :=
  sumWith (·+·) 0 (List.range b.rank) fun l => (b.uRow K n l).zmul (b.yCell k l)

def gRow (K n : ℕ) (b : Square) (i : ℕ) : Packed :=
  sumWith (·+·) 0 (List.range b.rank) fun k =>
    (sumWith (·+·) 0 (List.range b.J) fun e => Packed.term (e+b.shift) (b.uCell k i e)).mul
      (b.zRow K n k)

noncomputable section

def leftPoly (b : Square) (k i : ℕ) : ℤ[X] :=
  sumWith (·+·) 0 (List.range b.J) fun e => monomial (e+b.shift) (b.uCell k i e)

def uPoly (K n : ℕ) (b : Square) (l : ℕ) : ℤ[X] :=
  sumWith (·+·) 0 (List.range n) fun j => sumWith (·+·) 0 (List.range b.J) fun e =>
    monomial (K*j+e) (b.uCell l j e)

def gPoly (K n : ℕ) (b : Square) (i : ℕ) : ℤ[X] :=
  sumWith (·+·) 0 (List.range b.rank) fun k => b.leftPoly k i *
    sumWith (·+·) 0 (List.range b.rank) fun l => C (b.yCell k l) * b.uPoly K n l

lemma gRow_codes (K n : ℕ) (b : Square) (i : ℕ) : Codes (b.gRow K n i) (b.gPoly K n i) :=
  Codes.sum fun _ _ => (Codes.sum fun _ _ => Codes.term ..).mul
    (Codes.sum fun _ _ => (Codes.sum fun _ _ => Codes.sum fun _ _ => Codes.term ..).zmul _)

lemma leftPoly_degree (b : Square) (k i : ℕ) : (b.leftPoly k i).natDegree ≤ b.J-1+b.shift := by
  rw [leftPoly, sumWith_range]
  refine natDegree_sum_le_of_forall_le _ _ fun e he => (natDegree_monomial_le _).trans ?_
  have := mem_range.mp he
  omega

lemma leftPoly_value (b : Square) (k i : ℕ) (t : ℝ) :
    (b.leftPoly k i).eval₂ (Int.castRingHom ℝ) t = t^b.shift * b.uValue t k i := by
  rw [leftPoly, sumWith_range, eval₂_finset_sum, uValue, mul_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [eval₂_monomial, eq_intCast, pow_add]
  ring

lemma gPoly_slice {K n : ℕ} {b : Square} (h : b.shift+2*b.J ≤ K+1) (i : ℕ) {j : ℕ} (hj : j < n)
    (t : ℝ) : slice K t (b.gPoly K n i) j = b.gram t i j := by
  rcases Nat.eq_zero_or_pos b.J with h0|h0
  · have u0 (k j : ℕ) : b.uValue t k j = 0 := by simp [uValue, h0]
    have l0 (k i : ℕ) : b.leftPoly k i = 0 := by simp [leftPoly, h0, sumWith]
    simp only [gPoly, l0, zero_mul, gram, u0, sum_const_zero, mul_zero, slice, sumWith_range,
      coeff_zero, Int.cast_zero]
  have hK : 0 < K := by omega
  rw [slice_eq hK, gPoly, sumWith_range, form_finset, gram, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [sumWith_range, mul_sum, form_finset, mul_sum, mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [mul_left_comm, form_zmul, uPoly, sumWith_range, mul_sum, form_finset]
  have s : ∀ j' ∈ range n, form (layer K t fun i => if i = j then 1 else 0)
      (b.leftPoly k i * sumWith (·+·) 0 (List.range b.J) fun e =>
        monomial (K*j'+e) (b.uCell l j' e)) =
      if j' = j then t^b.shift * b.uValue t k i * b.uValue t l j else 0 := by
    intro j' _
    rw [sumWith_range, mul_sum, form_finset]
    have e : ∀ e ∈ range b.J, form (layer K t fun i => if i = j then 1 else 0)
        (b.leftPoly k i * monomial (K*j'+e) (b.uCell l j' e)) =
        t^b.shift * b.uValue t k i * (b.uCell l j' e * t^e * if j' = j then 1 else 0) := by
      intro e he
      have he := mem_range.mp he
      rw [form_layer_mul (b.leftPoly_degree k i) (e := e) (by omega) rfl, leftPoly_value]
    rw [sum_congr rfl e, ← mul_sum]
    split
    next hj' => subst hj'; simp only [mul_one]; rfl
    next => simp
  rw [sum_congr rfl s, sum_ite_eq', if_pos (mem_range.mpr hj)]
  ring

end
end Square

/-- Tests with fixed totals of the three slots, and their matrices. -/
structure PackedTest where
  slots : Row
  tabs : List Tab
  squares : List Square

namespace PackedTest

def tab (a : PackedTest) (i : ℕ) : Tab := a.tabs.getD i 0

def gRow (K : ℕ) (a : PackedTest) (i : ℕ) : Packed :=
  sumWith (·+·) 0 a.squares fun b => b.gRow K a.tabs.length i

def rowsValid (K : ℕ) (a : PackedTest) : Bool :=
  (List.range a.tabs.length).all fun i => (a.gRow K i).bound.blt half

def valid (K : ℕ) (a : PackedTest) : Bool :=
  a.squares.all (fun b => b.valid && (b.shift+2*b.J).ble (K+1)) && a.rowsValid K

/-- The two orders of a pair are combined. -/
def entry (K : ℕ) (a : PackedTest) (i j e : ℕ) : ℤ :=
  (a.gRow K i).block (K*a.tabs.length) (K*j+e) 1 +
    bif j.beq i then 0 else (a.gRow K j).block (K*a.tabs.length) (K*i+e) 1

def level (K : ℕ) (pair : Tab → Tab → Packed) (a : PackedTest) (i e : ℕ) : Packed :=
  sumWith (·+·) 0 (List.range (i+1)) fun j => (pair (a.tab i) (a.tab j)).zmul (a.entry K i j e)

noncomputable section

def levelPoly (K : ℕ) (poly : Tab → Tab → ℤ[X]) (a : PackedTest) (i e : ℕ) : ℤ[X] :=
  sumWith (·+·) 0 (List.range (i+1)) fun j => C (a.entry K i j e) * poly (a.tab i) (a.tab j)

variable {K : ℕ} {pair : Tab → Tab → Packed} {poly : Tab → Tab → ℤ[X]}

lemma level_codes (h : ∀ a b, Codes (pair a b) (poly a b)) (a : PackedTest) (i e : ℕ) :
    Codes (a.level K pair i e) (a.levelPoly K poly i e) :=
  Codes.sum fun _ _ => (h _ _).zmul _

def gPoly (K : ℕ) (a : PackedTest) (i : ℕ) : ℤ[X] :=
  sumWith (·+·) 0 a.squares fun b => b.gPoly K a.tabs.length i

def gram (a : PackedTest) (t : ℝ) (i j : ℕ) : ℝ :=
  sumWith (·+·) 0 a.squares fun b => b.gram t i j

lemma gPoly_slice {a : PackedTest} (h : a.valid K = true) (i : ℕ) {j : ℕ}
    (hj : j < a.tabs.length) (t : ℝ) : slice K t (a.gPoly K i) j = a.gram t i j := by
  simp only [valid, Bool.and_eq_true, List.all_eq_true] at h
  have g : ∀ b ∈ a.squares, b.shift+2*b.J ≤ K+1 := fun b hb => Nat.le_of_ble_eq_true (h.1 b hb).2
  clear h
  unfold gPoly gram
  generalize a.squares = l at g ⊢
  induction l with
  | nil => simp [sumWith, slice]
  | cons b l ih =>
    simp only [sumWith]
    rw [← ih fun c hc => g c (List.mem_cons_of_mem b hc),
      ← Square.gPoly_slice (g b List.mem_cons_self) i hj]
    simp only [slice, coeff_add, Int.cast_add, add_mul, sum_add_distrib]

lemma gram_nonneg {a : PackedTest} (h : a.valid K = true) {t : ℝ} (ht : 0 ≤ t)
    {V : ℕ → ℕ → ℝ} (hV : FormNonneg a.tabs.length V) :
    0 ≤ ∑ i ∈ range a.tabs.length, ∑ j ∈ range a.tabs.length, a.gram t i j * V i j := by
  simp only [valid, Bool.and_eq_true, List.all_eq_true] at h
  have g : ∀ b ∈ a.squares, b.valid = true := fun b hb => (h.1 b hb).1
  clear h
  unfold gram
  generalize a.squares = l at g ⊢
  induction l with
  | nil => simp [sumWith]
  | cons b l ih =>
    simp only [sumWith, add_mul, sum_add_distrib]
    exact add_nonneg (Square.gram_nonneg (g b List.mem_cons_self) ht hV)
      (ih fun c hc => g c (List.mem_cons_of_mem b hc))

lemma entry_value {a : PackedTest} (h : a.valid K = true) {i j : ℕ} (hi : i < a.tabs.length)
    (hj : j < a.tabs.length) (t : ℝ) : ∑ e ∈ range K, (a.entry K i j e : ℝ) * t^e =
      if i = j then a.gram t i i else a.gram t i j + a.gram t j i := by
  have hb : ∀ i < a.tabs.length, (a.gRow K i).bound < half := by
    simp only [valid, rowsValid, Bool.and_eq_true, List.all_eq_true, List.mem_range,
      Nat.blt_eq] at h
    exact h.2
  have c (i : ℕ) : Codes (a.gRow K i) (a.gPoly K i) := Codes.sum fun b _ => b.gRow_codes ..
  have d {i j : ℕ} (hi : i < a.tabs.length) (hj : j < a.tabs.length) :
      ∑ e ∈ range K, ((a.gRow K i).block (K*a.tabs.length) (K*j+e) 1 : ℝ) * t^e =
        a.gram t i j := by
    rw [← gPoly_slice h i hj, slice]
    refine sum_congr rfl fun e he => ?_
    rw [(c i).digit (hb i hi)]
    have := mem_range.mp he
    calc
      K*j+e < K*j+K := by omega
      _ = K*(j+1) := by ring
      _ ≤ K*a.tabs.length := Nat.mul_le_mul_left _ hj
  unfold entry
  split
  next e =>
    subst e
    simp only [show i.beq i = true from Nat.beq_refl i, cond_true, add_zero]
    exact d hi hi
  next e =>
    rw [show j.beq i = false from by
      cases h : j.beq i
      · rfl
      · exact (e (Nat.eq_of_beq_eq_true h).symm).elim]
    simp only [cond_false, Int.cast_add, add_mul, sum_add_distrib]
    rw [d hi hj, d hj hi]

/-- All rows together have a nonnegative value. -/
theorem value_nonneg {a : PackedTest} (h : a.valid K = true) {t : ℝ} (ht : 0 ≤ t) {w : ℕ → ℝ}
    (hV : FormNonneg a.tabs.length fun i j => form w (poly (a.tab i) (a.tab j)))
    (hs : ∀ i < a.tabs.length, ∀ j < a.tabs.length,
      form w (poly (a.tab i) (a.tab j)) = form w (poly (a.tab j) (a.tab i))) :
    0 ≤ ∑ i ∈ range a.tabs.length, ∑ e ∈ range K, t^e * form w (a.levelPoly K poly i e) := by
  refine (gram_nonneg h ht hV).trans (le_of_eq ?_)
  rw [Test.sum_half]
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_range.mp hi
  have e : ∀ e ∈ range K, t^e * form w (a.levelPoly K poly i e) =
      ∑ j ∈ range (i+1), (a.entry K i j e : ℝ) * t^e * form w (poly (a.tab i) (a.tab j)) := by
    intro e _
    rw [levelPoly, sumWith_range, form_finset, mul_sum]
    exact sum_congr rfl fun j _ => by rw [form_zmul]; ring
  rw [sum_congr rfl e, sum_comm]
  refine sum_congr rfl fun j hj => ?_
  have hj := mem_range.mp hj
  rw [← sum_mul, entry_value h hi (by omega) t]
  split
  next q => subst q; rfl
  next => rw [hs j (by omega) i hi]; ring

end
end PackedTest
end B26.Color
