import SizeCode

/-!
# Products of encoded polynomials

A finite sum with exponents that add under multiplication is evaluated by
multiplying two integers. A block of consecutive coefficients can be read
off from the value at a large power of two after adding an offset that
makes every coefficient positive.
-/

namespace B26.Color
open Finset Polynomial

namespace Packed

def mul (p q : Packed) : Packed := ⟨p.code*q.code, p.bound*q.bound⟩

/-- The sum of the absolute values of the coefficients. -/
def length (f : ℤ[X]) : ℕ := f.sum fun _ z => z.natAbs

/-- The bound controls the sum of all coefficients, so it is multiplicative. -/
def Codes (p : Packed) (f : ℤ[X]) : Prop :=
  f.eval (base:ℤ) = p.code ∧ length f ≤ p.bound

lemma length_eq (f : ℤ[X]) {s : Finset ℕ} (h : f.support ⊆ s) :
    length f = ∑ i ∈ s, (f.coeff i).natAbs :=
  Polynomial.sum_eq_of_subset _ (fun _ => rfl) h

lemma length_add (f g : ℤ[X]) : length (f+g) ≤ length f + length g := by
  rw [length_eq (f+g) (support_add (p := f) (q := g)), length_eq f subset_union_left,
    length_eq g subset_union_right, ← sum_add_distrib]
  exact sum_le_sum fun i _ => by rw [coeff_add]; exact Int.natAbs_add_le _ _

@[simp] lemma length_monomial (i : ℕ) (z : ℤ) : length (monomial i z) = z.natAbs := by
  rw [length, sum_monomial_index _ _ rfl]

@[simp] lemma length_zero : length 0 = 0 := by simp [length]

lemma length_sum {α : Type} (s : Finset α) (f : α → ℤ[X]) :
    length (∑ i ∈ s, f i) ≤ ∑ i ∈ s, length (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s h ih =>
    rw [sum_insert h, sum_insert h]
    exact (length_add _ _).trans (Nat.add_le_add_left ih _)

lemma length_mul (f g : ℤ[X]) : length (f*g) ≤ length f * length g := by
  rw [mul_eq_sum_sum]
  refine (length_sum _ _).trans ?_
  rw [length, Polynomial.sum, sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [Polynomial.sum]
  refine (length_sum _ _).trans (le_of_eq ?_)
  rw [length, Polynomial.sum, mul_sum]
  exact sum_congr rfl fun j _ => by rw [length_monomial, Int.natAbs_mul]

variable {p q : Packed} {f g : ℤ[X]}

lemma Codes.add (h : Codes p f) (k : Codes q g) : Codes (p+q) (f+g) :=
  ⟨by rw [eval_add, h.1, k.1]; rfl, (length_add f g).trans (Nat.add_le_add h.2 k.2)⟩

lemma Codes.mul (h : Codes p f) (k : Codes q g) : Codes (p.mul q) (f*g) :=
  ⟨by rw [eval_mul, h.1, k.1]; rfl, (length_mul f g).trans (Nat.mul_le_mul h.2 k.2)⟩

lemma Codes.zero : Codes 0 0 := ⟨eval_zero, by rw [length_zero]; exact Nat.zero_le _⟩

lemma Codes.term (i : ℕ) (z : ℤ) : Codes (term i z) (monomial i z) := by
  refine ⟨?_, (length_monomial i z).le⟩
  rw [eval_monomial]
  change z * (↑base : ℤ) ^ i = z * ↑(base^i)
  rw [Nat.cast_pow]

lemma Codes.sum {α : Type} {l : List α} {c : α → Packed} {t : α → ℤ[X]}
    (h : ∀ i ∈ l, Codes (c i) (t i)) :
    Codes (sumWith (·+·) 0 l c) (sumWith (·+·) 0 l t) := by
  induction l with
  | nil => exact Codes.zero
  | cons i l ih =>
    exact (h i List.mem_cons_self).add (ih fun j hj => h j (List.mem_cons_of_mem i hj))

noncomputable section

/-- Apply a list of real weights to the coefficients. -/
def form (w : ℕ → ℝ) (f : ℤ[X]) : ℝ := f.sum fun i z => (z:ℝ) * w i

variable (w : ℕ → ℝ)

lemma form_add (f g : ℤ[X]) : form w (f+g) = form w f + form w g :=
  sum_add_index f g _ (by simp) (by intros; push_cast; ring)

@[simp] lemma form_zero : form w 0 = 0 := by simp [form]

@[simp] lemma form_monomial (i : ℕ) (z : ℤ) : form w (monomial i z) = z * w i :=
  sum_monomial_index _ _ (by simp)

lemma form_sum {α : Type} (l : List α) (t : α → ℤ[X]) :
    form w (sumWith (·+·) 0 l t) = sumWith (·+·) 0 l fun i => form w (t i) := by
  induction l with
  | nil => simp [sumWith]
  | cons i l ih => simp only [sumWith, form_add, ih]

lemma form_eq (f : ℤ[X]) {n : ℕ} (h : f.natDegree < n) :
    form w f = ∑ i ∈ range n, (f.coeff i : ℝ) * w i :=
  sum_over_range' f (by simp) n h

lemma Codes.represents (h : Codes p f) : Represents w p (form w f) := by
  refine ⟨f.toFinsupp.coeff, ?_, rfl, fun i => ?_⟩
  · rw [← h.1, eval_eq_sum]
    rfl
  · by_cases hi : i ∈ f.support
    · refine le_trans ?_ h.2
      exact single_le_sum (f := fun i => (f.coeff i).natAbs) (fun _ _ => Nat.zero_le _) hi
    · rw [show f.toFinsupp.coeff i = f.coeff i from rfl, notMem_support_iff.mp hi]
      exact Nat.zero_le _

end

lemma sumWith_mul {α β : Type} (l : List α) (m : List β) (f : α → ℤ[X]) (g : β → ℤ[X]) :
    sumWith (·+·) 0 l f * sumWith (·+·) 0 m g =
      sumWith (·+·) 0 l fun i => sumWith (·+·) 0 m fun j => f i * g j := by
  simp only [sumWith_add, List.sum_map_mul_left, List.sum_map_mul_right]

end Packed
end B26.Color
