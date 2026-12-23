import LayerCode
import CornerCode

/-!
# Reading the coefficient of a corner

The digits are found by successive division, first by the outer places.
Then each division acts on a shorter number, and the outer blocks are
shared between corners.
-/

namespace B26.Color
open Finset Polynomial

namespace Packed

/-- The integer with positive digits, provided the first test below holds. -/
def lift (n : ℕ) (p : Packed) : ℕ := (p.code + halves n).toNat

/-- All coefficients lie in the first n places and are small. -/
def inRange (n : ℕ) (p : Packed) : Bool :=
  p.bound.blt half && decide (0 ≤ p.code + halves n) && (p.lift n).blt (base^n)

/-- Powers of the base, written so that the kernel computes them quickly. -/
def chunk (w j x : ℕ) : ℕ := x / base^(w*j) % base^w

lemma base_pow_nat (n : ℕ) : base^n = 2^(bits*n) := by rw [base_eq, ← pow_mul]

lemma chunk_eq (w j x : ℕ) : chunk w j x = x / 2^(bits*(w*j)) % 2^(bits*w) := by
  rw [chunk, base_pow_nat, base_pow_nat]

lemma chunk_chunk {w j W i x : ℕ} (h : w*(j+1) ≤ W) :
    chunk w j (chunk W i x) = x / 2^(bits*(W*i+w*j)) % 2^(bits*w) := by
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le h
  have e : 2^(bits*W) = 2^(bits*(w*j)) * 2^(bits*(w+r)) := by
    rw [← pow_add]
    congr 1
    rw [hr]
    ring
  rw [chunk_eq, chunk_eq]
  rw [e, Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, ← pow_add,
    Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (Nat.mul_le_mul_left bits (Nat.le_add_right w r))),
    ← Nat.mul_add]

lemma base_pow (n : ℕ) : ((2^(bits*n) : ℕ) : ℤ) = (base:ℤ)^n := by
  rw [pow_mul, Nat.cast_pow, base_eq]

lemma halves_one : (halves 1 : ℤ) = half := by
  rw [halves_eq, sum_range_one, pow_zero, mul_one]

variable {p : Packed} {f : ℤ[X]} {n : ℕ}

lemma inRange_iff : p.inRange n = true ↔
    p.bound < half ∧ 0 ≤ p.code + halves n ∧ p.lift n < 2^(bits*n) := by
  simp [inRange, and_assoc, base_pow_nat]

lemma lift_digit (h : Codes p f) (hr : p.inRange n = true) {i : ℕ} (hi : i < n) :
    ((p.lift n / 2^(bits*i) % 2^(bits*1) : ℕ) : ℤ) = f.coeff i + half := by
  obtain ⟨hb,h0,_⟩ := inRange_iff.mp hr
  have e := h.digit hb hi
  rw [block, halves_one, base_pow_nat, base_pow_nat] at e
  rw [Int.natCast_mod, Int.natCast_div, lift, Int.toNat_of_nonneg h0]
  linarith

lemma half_pos' : (0:ℤ) < half := Int.natCast_pos.mpr (Nat.two_pow_pos _)

/-- The size of the integer shows that there are no further coefficients. -/
lemma coeff_zero_of_range (h : Codes p f) (hr : p.inRange n = true) {i : ℕ} (hi : n ≤ i) :
    f.coeff i = 0 := by
  obtain ⟨hb,h0,h1⟩ := inRange_iff.mp hr
  have two := half_two
  have small := h.coeff_lt hb
  clear hb
  have hH : (0:ℤ) < half := half_pos'
  have hB : (0:ℤ) < base := by rw [← two]; exact add_pos hH hH
  let l := f.natDegree+1
  have s : f.eval (base:ℤ) = ∑ j ∈ range n, f.coeff j * (base:ℤ)^j +
      (∑ j ∈ range l, f.coeff (n+j) * (base:ℤ)^j) * (base:ℤ)^n := by
    rw [eval_eq_sum_range' (n := n+l) (by omega), sum_range_add, sum_mul]
    exact congrArg (_ + ·) (sum_congr rfl fun j _ => by rw [pow_add]; ring)
  set r := ∑ j ∈ range l, f.coeff (n+j) * (base:ℤ)^j with hr'
  have d0 (o : ℕ) : ∀ j, 0 ≤ f.coeff (o+j) + half := fun j => by have := small (o+j); omega
  have d1 (o : ℕ) : ∀ j, f.coeff (o+j) + half < base := fun j => by have := small (o+j); omega
  have b := digits_bound (d := fun j => f.coeff (0+j) + half) (d0 0) (d1 0) n
  have t : p.code + halves n = ∑ j ∈ range n, (f.coeff (0+j) + half) * (base:ℤ)^j +
      r * (base:ℤ)^n := by
    rw [← h.1, s, halves_eq]
    simp only [add_mul, sum_add_distrib, zero_add]
    ring
  have h1' : p.code + halves n < (base:ℤ)^n := by
    rw [← base_pow, ← Int.toNat_of_nonneg h0]
    exact_mod_cast h1
  have pos : 0 < (base:ℤ)^n := pow_pos hB n
  have r0 : r = 0 := by
    have a : r * (base:ℤ)^n < 1 * (base:ℤ)^n := by linarith [b.1]
    have c : -1 * (base:ℤ)^n < r * (base:ℤ)^n := by linarith [b.2]
    have a' := lt_of_mul_lt_mul_right a pos.le
    have c' := lt_of_mul_lt_mul_right c pos.le
    omega
  by_cases hl : i < n+l
  · have e1 := digits_block (d := fun j => f.coeff (n+j) + half) (d0 n) (d1 n)
      (i := i-n) (k := 1) (n := l) (by omega) 0
    have h2 : (0:ℤ) ≤ half ∧ (half:ℤ) < base :=
      ⟨hH.le, by rw [← two]; exact lt_add_of_pos_left _ hH⟩
    have e2 := digits_block (d := fun _ => (half:ℤ)) (fun _ => h2.1) (fun _ => h2.2)
      (i := i-n) (k := 1) (n := l) (by omega) 0
    have q : ∑ j ∈ range l, (f.coeff (n+j) + half) * (base:ℤ)^j =
        ∑ j ∈ range l, (half:ℤ) * (base:ℤ)^j := by
      simp only [add_mul, sum_add_distrib]
      rw [← hr', r0, zero_add]
    rw [q, e2, sum_range_one, sum_range_one, add_zero, pow_zero, mul_one, mul_one,
      show n+(i-n) = i by omega] at e1
    linarith
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

end Packed

/-- Evaluate a number before it is used, so that equal numbers give equal terms. -/
def force {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  match n with
  | 0 => f 0
  | k+1 => f (k+1)

lemma force_eq {α : Type} (n : ℕ) (f : ℕ → α) : force n f = f n := by cases n <;> rfl

/-- The digit of a corner in block l of x. -/
def cornerDigit (p f x l : ℕ) : Corner → ℤ
  | ⟨a,b,c,d⟩ => (Packed.chunk 1 a (Packed.chunk (p+1) b (Packed.chunk ((p+1)*(f+1)) c
    (Packed.chunk ((p+1)*((f+1)*(f+1))) d (Packed.chunk (box p f) l x)))) : ℤ) -
      (Packed.half : ℤ)

/-- The same digit for a corner whose entries are not yet evaluated. -/
def forcedDigit (p f x l : ℕ) (s : Corner) : ℤ :=
  force s.a fun a => force s.b fun b => force s.c fun c => force s.d fun d =>
    cornerDigit p f x l ⟨a,b,c,d⟩

lemma forcedDigit_eq (p f x l : ℕ) (s : Corner) :
    forcedDigit p f x l s = cornerDigit p f x l s := by
  simp only [forcedDigit, force_eq]

lemma cornerDigit_eq {p f n l : ℕ} {c : Packed} {g : ℤ[X]} (h : Packed.Codes c g)
    (hr : c.inRange (box p f*n) = true) (hl : l < n) {s : Corner} (ha : s.a ≤ p) (hb : s.b ≤ f)
    (hc : s.c ≤ f) (hd : s.d ≤ f) :
    cornerDigit p f (c.lift (box p f*n)) l s = g.coeff (s.place p f + box p f*l) := by
  have w1 : 1*(s.a+1) ≤ p+1 := by omega
  have w2 : (p+1)*(s.b+1) ≤ (p+1)*(f+1) := Nat.mul_le_mul_left _ (by omega)
  have w3 : (p+1)*(f+1)*(s.c+1) ≤ (p+1)*((f+1)*(f+1)) := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have w4 : (p+1)*((f+1)*(f+1))*(s.d+1) ≤ box p f := by
    rw [box, mul_assoc, mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))
  have step {w j W q x : ℕ} (hw : w*(j+1) ≤ W) :
      Packed.chunk w j (x / 2^(Packed.bits*q) % 2^(Packed.bits*W)) =
        x / 2^(Packed.bits*(q+w*j)) % 2^(Packed.bits*w) := by
    have e := Packed.chunk_chunk (w := w) (j := j) (W := W) (i := 0)
      (x := x / 2^(Packed.bits*q)) hw
    rw [Packed.chunk_eq, Packed.chunk_eq, mul_zero, mul_zero, pow_zero, Nat.div_one, zero_add,
      Nat.div_div_eq_div_mul, ← pow_add, ← mul_add] at e
    rw [Packed.chunk_eq]
    exact e
  have inside : s.place p f + box p f*l < box p f*n := by
    have := place_lt ha hb hc hd
    calc
      _ < box p f + box p f*l := by omega
      _ = box p f*(l+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hl
  change (Packed.chunk 1 s.a (Packed.chunk (p+1) s.b (Packed.chunk ((p+1)*(f+1)) s.c
    (Packed.chunk ((p+1)*((f+1)*(f+1))) s.d (Packed.chunk (box p f) l
      (c.lift (box p f*n)))))) : ℤ) - (Packed.half : ℤ) = _
  rw [show Packed.chunk (box p f) l (c.lift (box p f*n)) = c.lift (box p f*n) /
    2^(Packed.bits*(box p f*l)) % 2^(Packed.bits*box p f) from Packed.chunk_eq .., step w4, step w3, step w2,
    step w1, show box p f*l + (p+1)*((f+1)*(f+1))*s.d + (p+1)*(f+1)*s.c + (p+1)*s.b + 1*s.a =
      s.place p f + box p f*l by unfold Corner.place; ring,
    Packed.lift_digit h hr inside]
  ring

end B26.Color
