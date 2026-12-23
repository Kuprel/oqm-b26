import Extract
import TransferAll
import RowCode

/-!
# Changing to the coordinates of the original polynomial

The complement transform is a binomial transform in each of the four
corner entries. As a product of four polynomials it can be applied to an
encoded array. Coefficients at impossible corners have weight zero and
need not be computed or removed.
-/

namespace B26.Color
open Finset Polynomial Packed

/-- The falling factorial of z+δx of length l, as a polynomial in x. -/
def fallCode (δ : ℕ) (z : ℤ) : ℕ → Packed
  | 0 => Packed.term 0 1
  | l+1 => (fallCode δ z l).mul (Packed.term 0 (z-l) + Packed.term 1 δ)

/-- The coefficient of one corner, as a polynomial in the size. -/
def cellCode (p f L δ : ℕ) (E : ℤ) (xs : List ℕ) (s : Corner) : Packed :=
  bif s.inside p f then
    (sumWith (·+·) 0 (List.range L) fun l => (fallCode δ (E+s.size) l).mul
      (sumWith (·+·) 0 (List.range xs.length) fun e =>
        Packed.term e (cornerDigit p f (xs.getD e 0) l s))).zmul
      ((-1)^s.size * ((s.fill p f 0).dropFac : ℤ))
  else 0

/-- One column of Pascal's triangle. -/
def pascal (st n s : ℕ) : Packed :=
  sumWith (·+·) 0 (List.range (n+1)) fun j => Packed.term (st*j) (j.choose s)

def moveCode (R p f : ℕ) (cell : Corner → Packed) : Packed :=
  sumWith (·+·) 0 (List.range (f+1)) fun d => (pascal (R*((p+1)*((f+1)*(f+1)))) f d).mul
    (sumWith (·+·) 0 (List.range (f+1)) fun c => (pascal (R*((p+1)*(f+1))) f c).mul
      (sumWith (·+·) 0 (List.range (f+1)) fun b => (pascal (R*(p+1)) f b).mul
        (sumWith (·+·) 0 (List.range (p+1)) fun a => (pascal R p a).mul (cell ⟨a,b,c,d⟩))))

noncomputable section

def fallPoly (δ : ℕ) (z : ℤ) : ℕ → ℤ[X]
  | 0 => monomial 0 1
  | l+1 => fallPoly δ z l * (monomial 0 (z-l) + monomial 1 (δ:ℤ))

lemma fallCode_codes (δ : ℕ) (z : ℤ) (l : ℕ) : Codes (fallCode δ z l) (fallPoly δ z l) := by
  induction l with
  | zero => exact Codes.term ..
  | succ l ih => exact ih.mul ((Codes.term ..).add (Codes.term ..))

lemma fallPoly_degree (δ : ℕ) (z : ℤ) (l : ℕ) : (fallPoly δ z l).natDegree ≤ l := by
  induction l with
  | zero => exact natDegree_monomial_le _
  | succ l ih =>
    refine natDegree_mul_le.trans (Nat.add_le_add ih ?_)
    refine natDegree_add_le_of_degree_le ((natDegree_monomial_le _).trans (by omega))
      (natDegree_monomial_le _)

lemma fallPoly_fixed (z : ℤ) (l : ℕ) : (fallPoly 0 z l).natDegree = 0 := by
  induction l with
  | zero => exact Nat.le_zero.mp (natDegree_monomial_le _)
  | succ l ih =>
    have c : (monomial 0 (z-l) + monomial 1 ((0:ℕ):ℤ) : ℤ[X]).natDegree = 0 := by
      rw [Nat.cast_zero, monomial_zero_right, add_zero]
      exact Nat.le_zero.mp (natDegree_monomial_le _)
    have m := natDegree_mul_le (p := fallPoly 0 z l) (q := monomial 0 (z-l) + monomial 1 ((0:ℕ):ℤ))
    rw [ih, c] at m
    exact Nat.le_zero.mp m

lemma fallPoly_value (δ : ℕ) (z : ℤ) (l : ℕ) {w n : ℕ} (h : (w:ℤ) = z+δ*n) :
    (fallPoly δ z l).eval₂ (Int.castRingHom ℝ) n = w.descFactorial l := by
  induction l with
  | zero => simp [fallPoly]
  | succ l ih =>
    rw [fallPoly, eval₂_mul, ih, eval₂_add, eval₂_monomial, eval₂_monomial,
      Nat.descFactorial_succ]
    have h' : (w:ℝ) = z+δ*n := by exact_mod_cast h
    rcases Nat.lt_or_ge w l with k|k
    · rw [Nat.descFactorial_of_lt k]
      simp
    · rw [Nat.cast_mul, Nat.cast_sub k, h']
      simp only [eq_intCast]
      push_cast
      ring

def cellPoly (p f L K δ : ℕ) (E : ℤ) (dig : ℕ → ℕ → Corner → ℤ) (s : Corner) : ℤ[X] :=
  if s.inside p f then
    C ((-1)^s.size * ((s.fill p f 0).dropFac : ℤ)) *
      sumWith (·+·) 0 (List.range L) fun l => fallPoly δ (E+s.size) l *
        sumWith (·+·) 0 (List.range K) fun e => monomial e (dig e l s)
  else 0

lemma cellCode_codes (p f L δ : ℕ) (E : ℤ) (xs : List ℕ) (s : Corner) :
    Codes (cellCode p f L δ E xs s)
      (cellPoly p f L xs.length δ E (fun e l s => cornerDigit p f (xs.getD e 0) l s) s) := by
  unfold cellCode cellPoly
  cases s.inside p f
  · exact Codes.zero
  · exact (Codes.sum fun _ _ => (fallCode_codes _ _ _).mul
      (Codes.sum fun _ _ => Codes.term ..)).zmul _

/-- The powers of the size after the move. A fixed size adds none. -/
def Room (δ K L R : ℕ) : Prop := K+(if δ = 0 then 1 else L) ≤ R+1

lemma cellPoly_degree {p f L K R δ : ℕ} {E : ℤ} {dig : ℕ → ℕ → Corner → ℤ} {s : Corner}
    (h : Room δ K L R) (hR : 0 < R) (hK : 0 < K) : (cellPoly p f L K δ E dig s).natDegree ≤ R-1 := by
  unfold cellPoly
  split
  · refine (natDegree_C_mul_le _ _).trans ?_
    rw [sumWith_range]
    refine natDegree_sum_le_of_forall_le _ _ fun l hl => ?_
    have hl := mem_range.mp hl
    have hf : (fallPoly δ (E+s.size) l).natDegree ≤ R-K := by
      unfold Room at h
      split at h
      next z => rw [z, fallPoly_fixed]; exact Nat.zero_le _
      next => exact (fallPoly_degree _ _ _).trans (by omega)
    have hKR : K ≤ R := by unfold Room at h; split at h <;> omega
    refine natDegree_mul_le.trans ((Nat.add_le_add hf (?_ : _ ≤ K-1)).trans (by omega))
    rw [sumWith_range]
    refine natDegree_sum_le_of_forall_le _ _ fun e he => (natDegree_monomial_le _).trans ?_
    have := mem_range.mp he
    omega
  · simp

def pascalPoly (st n s : ℕ) : ℤ[X] :=
  sumWith (·+·) 0 (List.range (n+1)) fun j => monomial (st*j) (j.choose s : ℤ)

def movePoly (R p f : ℕ) (cell : Corner → ℤ[X]) : ℤ[X] :=
  sumWith (·+·) 0 (List.range (f+1)) fun d => pascalPoly (R*((p+1)*((f+1)*(f+1)))) f d *
    (sumWith (·+·) 0 (List.range (f+1)) fun c => pascalPoly (R*((p+1)*(f+1))) f c *
      (sumWith (·+·) 0 (List.range (f+1)) fun b => pascalPoly (R*(p+1)) f b *
        (sumWith (·+·) 0 (List.range (p+1)) fun a => pascalPoly R p a * cell ⟨a,b,c,d⟩)))

lemma moveCode_codes (R p f : ℕ) {cell : Corner → Packed} {poly : Corner → ℤ[X]}
    (h : ∀ s, Codes (cell s) (poly s)) : Codes (moveCode R p f cell) (movePoly R p f poly) :=
  Codes.sum fun _ _ => (Codes.sum fun _ _ => Codes.term ..).mul
    (Codes.sum fun _ _ => (Codes.sum fun _ _ => Codes.term ..).mul
      (Codes.sum fun _ _ => (Codes.sum fun _ _ => Codes.term ..).mul
        (Codes.sum fun _ _ => (Codes.sum fun _ _ => Codes.term ..).mul (h _))))

/-- Corners with entries below the radices. -/
def corners (p f : ℕ) : Finset Corner :=
  (range (f+1) ×ˢ (range (f+1) ×ˢ (range (f+1) ×ˢ range (p+1)))).image
    fun x => ⟨x.2.2.2,x.2.2.1,x.2.1,x.1⟩

lemma mem_corners {p f : ℕ} {s : Corner} :
    s ∈ corners p f ↔ s.a ≤ p ∧ s.b ≤ f ∧ s.c ≤ f ∧ s.d ≤ f := by
  unfold corners
  simp only [mem_image, mem_product, mem_range, Prod.exists]
  constructor
  · rintro ⟨d,c,b,a,⟨hd,hc,hb,ha⟩,rfl⟩
    exact ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
      by dsimp only; omega⟩
  · rintro ⟨ha,hb,hc,hd⟩
    exact ⟨s.d,s.c,s.b,s.a,⟨by omega,by omega,by omega,by omega⟩,rfl⟩

lemma sum_corners {M : Type} [AddCommMonoid M] (p f : ℕ) (F : Corner → M) :
    ∑ s ∈ corners p f, F s = ∑ d ∈ range (f+1), ∑ c ∈ range (f+1), ∑ b ∈ range (f+1),
      ∑ a ∈ range (p+1), F ⟨a,b,c,d⟩ := by
  unfold corners
  rw [sum_image (by
    rintro ⟨d,c,b,a⟩ _ ⟨d',c',b',a'⟩ _ h
    simp only [Corner.mk.injEq] at h
    simp only [Prod.mk.injEq]
    exact ⟨h.2.2.2,h.2.2.1,h.2.1,h.1⟩)]
  simp only [sum_product]

lemma pascal_product (R p f : ℕ) (s : Corner) :
    pascalPoly (R*((p+1)*((f+1)*(f+1)))) f s.d * (pascalPoly (R*((p+1)*(f+1))) f s.c *
      (pascalPoly (R*(p+1)) f s.b * pascalPoly R p s.a)) =
    ∑ j ∈ corners p f, monomial (R*j.place p f+0) (((j.a.choose s.a * j.b.choose s.b) *
      (j.c.choose s.c * j.d.choose s.d) : ℕ) : ℤ) := by
  rw [sum_corners]
  simp only [pascalPoly, sumWith_range]
  rw [sum_mul]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_mul, mul_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_mul, mul_sum, mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [monomial_mul_monomial, monomial_mul_monomial, monomial_mul_monomial]
  refine congrArg₂ (fun n (x : ℤ) => (monomial n x : ℤ[X])) ?_ ?_
  · unfold Corner.place
    ring
  · push_cast
    ring

/-- The transform, for weights that depend on the final corner. -/
lemma movePoly_value {R p f : ℕ} (hR : 0 < R) {cell : Corner → ℤ[X]}
    (hd : ∀ s, (cell s).natDegree ≤ R-1) (t : ℝ) (v : ℕ → ℝ) :
    form (layer R t v) (movePoly R p f cell) = ∑ s ∈ corners p f,
      (cell s).eval₂ (Int.castRingHom ℝ) t * ∑ j ∈ corners p f,
        (((j.a.choose s.a * j.b.choose s.b) * (j.c.choose s.c * j.d.choose s.d) : ℕ) : ℝ) *
          v (j.place p f) := by
  have expand : movePoly R p f cell = ∑ s ∈ corners p f, ∑ j ∈ corners p f, cell s *
      monomial (R*j.place p f+0) (((j.a.choose s.a * j.b.choose s.b) *
        (j.c.choose s.c * j.d.choose s.d) : ℕ) : ℤ) := by
    rw [sum_corners]
    simp only [movePoly, sumWith_range]
    refine sum_congr rfl fun d _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    have e := pascal_product R p f ⟨a,b,c,d⟩
    dsimp only at e ⊢
    rw [← mul_sum, ← e]
    ring
  rw [expand, form_finset]
  refine sum_congr rfl fun s _ => ?_
  rw [form_finset, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [form_layer_mul (hd s) (e := 0) (by omega) rfl]
  push_cast
  ring

end
end B26.Color
