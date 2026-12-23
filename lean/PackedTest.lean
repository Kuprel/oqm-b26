import LayerCode
import GramMatrix

/-!
# Positive matrices stored as packed rows

Each row of a certificate matrix is one natural number. The entries are
defined as its digits, so nothing has to be proved about the packing.
Products of matrices are again computed with whole rows.
-/

namespace B26.Color
open Finset Polynomial Packed

/-- Signed entry i of a row with w bits for each entry. -/
def digit (w x i : ℕ) : ℤ := ((x / 2^(w*i) % 2^w : ℕ) : ℤ) - ((2^(w-1) : ℕ) : ℤ)

/-- The symmetric matrix y, an approximate factor l, and the change of
basis u with J coefficients for each entry. The whole form is multiplied
by the size to the power shift. -/
structure Square where
  shift : ℕ
  rank : ℕ
  J : ℕ
  wy : ℕ
  wl : ℕ
  wu : ℕ
  y : List ℕ
  l : List ℕ
  u : List ℕ

namespace Square

def yCell (b : Square) (i j : ℕ) : ℤ :=
  bif j.ble i then digit b.wy (b.y.getD i 0) j else digit b.wy (b.y.getD j 0) i

def lCell (b : Square) (i k : ℕ) : ℤ :=
  bif k.ble i then digit b.wl (b.l.getD i 0) k else 0

def uCell (b : Square) (k j e : ℕ) : ℤ := digit b.wu (b.u.getD k 0) (b.J*j+e)

/-- Column k of l. -/
def lCol (b : Square) (k : ℕ) : Packed :=
  sumWith (·+·) 0 (List.range b.rank) fun j => Packed.term j (b.lCell j k)

/-- Row i of y minus the product of l with its transpose. -/
def remRow (b : Square) (i : ℕ) : Packed :=
  sumWith (·+·) 0 (List.range b.rank) (fun j => Packed.term j (b.yCell i j)) +
    sumWith (·+·) 0 (List.range b.rank) fun k => (b.lCol k).zmul (-b.lCell i k)

def rowValid (b : Square) (i : ℕ) : Bool :=
  (b.remRow i).bound.blt half && decide
    (sumWith (·+·) 0 (List.range b.rank) (fun j => (((b.remRow i).block b.rank j 1).natAbs : ℤ)) ≤
      2 * (b.remRow i).block b.rank i 1)

def valid (b : Square) : Bool := (List.range b.rank).all b.rowValid

noncomputable section

def lColPoly (b : Square) (k : ℕ) : ℤ[X] :=
  sumWith (·+·) 0 (List.range b.rank) fun j => monomial j (b.lCell j k)

def remPoly (b : Square) (i : ℕ) : ℤ[X] :=
  sumWith (·+·) 0 (List.range b.rank) (fun j => monomial j (b.yCell i j)) +
    sumWith (·+·) 0 (List.range b.rank) fun k => C (-b.lCell i k) * b.lColPoly k

lemma remRow_codes (b : Square) (i : ℕ) : Codes (b.remRow i) (b.remPoly i) :=
  (Codes.sum fun _ _ => Codes.term ..).add
    (Codes.sum fun _ _ => (Codes.sum fun _ _ => Codes.term ..).zmul _)

lemma coeff_line {r j : ℕ} (hj : j < r) (f : ℕ → ℤ) :
    (sumWith (·+·) 0 (List.range r) fun i => monomial i (f i) : ℤ[X]).coeff j = f j := by
  rw [sumWith_range, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [sum_ite_eq' , if_pos (mem_range.mpr hj)]

lemma remPoly_coeff (b : Square) {i j : ℕ} (hj : j < b.rank) : (b.remPoly i).coeff j =
    b.yCell i j - ∑ k ∈ range b.rank, b.lCell i k * b.lCell j k := by
  rw [remPoly, coeff_add, coeff_line hj, sumWith_range, finsetSum_coeff, sub_eq_add_neg,
    ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [coeff_C_mul, lColPoly, coeff_line hj]
  ring

lemma yCell_symm (b : Square) (i j : ℕ) : b.yCell i j = b.yCell j i := by
  unfold yCell
  rcases lt_trichotomy i j with h|h|h
  · rw [Bool.eq_false_iff.mpr fun e => absurd (Nat.le_of_ble_eq_true e) (not_le.mpr h),
      Nat.ble_eq_true_of_le h.le]
    rfl
  · rw [h]
  · rw [Bool.eq_false_iff.mpr fun e => absurd (Nat.le_of_ble_eq_true e) (not_le.mpr h),
      Nat.ble_eq_true_of_le h.le]
    rfl

/-- An entry of the change of basis as a real number. -/
def uValue (b : Square) (t : ℝ) (k j : ℕ) : ℝ := ∑ e ∈ range b.J, (b.uCell k j e : ℝ) * t^e

/-- The coefficient of the pairing of tests i and j. -/
def gram (b : Square) (t : ℝ) (i j : ℕ) : ℝ :=
  t^b.shift * ∑ k ∈ range b.rank, b.uValue t k i *
    ∑ l ∈ range b.rank, (b.yCell k l : ℝ) * b.uValue t l j

theorem gram_nonneg {b : Square} (h : b.valid = true) {t : ℝ} (ht : 0 ≤ t) {n : ℕ}
    {V : ℕ → ℕ → ℝ} (hV : FormNonneg n V) :
    0 ≤ ∑ i ∈ range n, ∑ j ∈ range n, b.gram t i j * V i j := by
  have hd : ∀ i < b.rank, ∑ j ∈ range b.rank,
      |(b.yCell i j : ℝ) - ∑ k ∈ range b.rank, (b.lCell i k : ℝ) * b.lCell j k| ≤
      2 * ((b.yCell i i : ℝ) - ∑ k ∈ range b.rank, (b.lCell i k : ℝ) * b.lCell i k) := by
    intro i hi
    have e := List.all_eq_true.mp h i (List.mem_range.mpr hi)
    simp only [rowValid, Bool.and_eq_true, decide_eq_true_eq, Nat.blt_eq] at e
    obtain ⟨hb,e⟩ := e
    have c := b.remRow_codes i
    rw [sumWith_range, c.digit hb hi, b.remPoly_coeff hi] at e
    rw [sum_congr rfl fun j hj => by
      rw [c.digit hb (mem_range.mp hj), b.remPoly_coeff (mem_range.mp hj)]] at e
    simp only [Int.natCast_natAbs] at e
    exact_mod_cast e
  have k := certified_nonneg (n := n) (m := b.rank) (fun i j => (b.yCell i j : ℝ))
    (fun i j => (b.lCell i j : ℝ)) (b.uValue t)
    (fun k j => ∑ l ∈ range b.rank, (b.yCell k l : ℝ) * b.uValue t l j)
    (fun i _ j _ => by rw [b.yCell_symm]) hd (fun _ _ _ _ => rfl) hV
  refine (mul_nonneg (pow_nonneg ht b.shift) k).trans (le_of_eq ?_)
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by rw [gram]; ring

end
end Square
end B26.Color
