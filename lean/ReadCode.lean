import BoxSum

/-!
# Reading the arrays

A block of the moved array is a polynomial in the size. For the original
polynomial the powers of the size lie in separate integers, one digit
for each power.
-/

namespace B26.Color
open Finset Polynomial Packed

/-- The block of R digits at a corner, as an integer. -/
def cornerBlock (R p f x : ℕ) (s : Corner) : ℤ :=
  force s.a fun a => force s.b fun b => force s.c fun c => force s.d fun d =>
    (Packed.chunk R a (Packed.chunk (R*(p+1)) b (Packed.chunk (R*((p+1)*(f+1))) c
      (Packed.chunk (R*((p+1)*((f+1)*(f+1)))) d x))) : ℤ) - (Packed.halves R : ℤ)

/-- The moved array, collected by symmetry class. -/
def readMoved (R p f : ℕ) (C : Classes) (g : Tab → Tab) (m : Packed) : Packed :=
  gather R C fun t => ⟨cornerBlock R p f (m.lift (R*box p f)) (g t).corner, m.bound⟩

/-- Digits of separate integers for each power of the size. -/
def readFixed (R p : ℕ) (C : Classes) (xs : List ℕ) : Packed :=
  gather R C fun t => sumWith (·+·) 0 (List.range xs.length) fun e =>
    Packed.term e (forcedDigit p p (xs.getD e 0) 0 t.corner * (t.fac : ℤ))

noncomputable section

def blockPoly (R i : ℕ) (f : ℤ[X]) : ℤ[X] := ∑ j ∈ range R, monomial j (f.coeff (i+j))

lemma blockPoly_length (R i : ℕ) (f : ℤ[X]) : Packed.length (blockPoly R i f) ≤ Packed.length f := by
  refine (Packed.length_sum _ _).trans ?_
  simp only [Packed.length_monomial]
  have e : ∑ j ∈ range R, (f.coeff (i+j)).natAbs = ∑ k ∈ (range R).map (addLeftEmbedding i),
      (f.coeff k).natAbs := by rw [sum_map]; rfl
  rw [e, Packed.length_eq f (subset_union_left (s₂ := (range R).map (addLeftEmbedding i)))]
  exact sum_le_sum_of_subset subset_union_right

lemma blockPoly_degree (R i : ℕ) (f : ℤ[X]) : (blockPoly R i f).natDegree ≤ R-1 := by
  refine natDegree_sum_le_of_forall_le _ _ fun e he => (natDegree_monomial_le _).trans ?_
  have := mem_range.mp he
  omega

lemma blockPoly_value (R i : ℕ) (f : ℤ[X]) (x : ℝ) :
    (blockPoly R i f).eval₂ (Int.castRingHom ℝ) x = ∑ e ∈ range R, (f.coeff (i+e) : ℝ) * x^e := by
  rw [blockPoly, eval₂_finsetSum]
  simp only [eval₂_monomial, eq_intCast]

variable {c : Packed} {h : ℤ[X]}

lemma lift_block (hc : Codes c h) {n i k : ℕ} (hr : c.inRange n = true) (hi : i+k ≤ n) :
    ((c.lift n / 2^(bits*i) % 2^(bits*k) : ℕ) : ℤ) - halves k = (blockPoly k i h).eval (base:ℤ) := by
  obtain ⟨hb,h0,_⟩ := Packed.inRange_iff.mp hr
  have e := Packed.block_eq hc.1 (hc.coeff_lt hb) hi
  unfold Packed.block at e
  rw [Packed.base_pow_nat, Packed.base_pow_nat] at e
  rw [Int.natCast_mod, Int.natCast_div, lift, Int.toNat_of_nonneg h0, e, blockPoly,
    eval_finset_sum]
  simp only [eval_monomial]

lemma cornerBlock_codes {R p f : ℕ} (hc : Codes c h) (hr : c.inRange (R*box p f) = true)
    {s : Corner} (hs : s ∈ corners p f) :
    Codes ⟨cornerBlock R p f (c.lift (R*box p f)) s,c.bound⟩ (blockPoly R (R*s.place p f) h) := by
  obtain ⟨ha,hb,hc',hd⟩ := mem_corners.mp hs
  refine ⟨?_,(blockPoly_length _ _ _).trans hc.2⟩
  have w1 : R*(s.a+1) ≤ R*(p+1) := Nat.mul_le_mul_left _ (by omega)
  have w2 : R*(p+1)*(s.b+1) ≤ R*((p+1)*(f+1)) := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have w3 : R*((p+1)*(f+1))*(s.c+1) ≤ R*((p+1)*((f+1)*(f+1))) := by
    rw [mul_assoc, mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))
  have step {w j W q x : ℕ} (hw : w*(j+1) ≤ W) :
      Packed.chunk w j (x / 2^(bits*q) % 2^(bits*W)) =
        x / 2^(bits*(q+w*j)) % 2^(bits*w) := by
    have e := Packed.chunk_chunk (w := w) (j := j) (W := W) (i := 0)
      (x := x / 2^(bits*q)) hw
    rw [Packed.chunk_eq, Packed.chunk_eq, mul_zero, mul_zero, pow_zero, Nat.div_one, zero_add,
      Nat.div_div_eq_div_mul, ← pow_add, ← mul_add] at e
    rw [Packed.chunk_eq]
    exact e
  have inside : R*s.place p f + R ≤ R*box p f := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ (place_lt ha hb hc' hd)
  rw [← lift_block hc hr inside]
  unfold cornerBlock
  simp only [force_eq]
  rw [show Packed.chunk (R*((p+1)*((f+1)*(f+1)))) s.d (c.lift (R*box p f)) =
    c.lift (R*box p f) / 2^(bits*(R*((p+1)*((f+1)*(f+1)))*s.d)) %
      2^(bits*(R*((p+1)*((f+1)*(f+1))))) from Packed.chunk_eq .., step w3, step w2, step w1,
    show R*((p+1)*((f+1)*(f+1)))*s.d + R*((p+1)*(f+1))*s.c + R*(p+1)*s.b + R*s.a =
      R*s.place p f by unfold Corner.place; ring]

variable {P Q S : Poly Three} {p q r : ℕ}

theorem readMoved_represents {C : Classes} (hC : C.valid p q = true)
    (hs : Shape p q r P Q S) (hp : Odd p) {R f : ℕ} (hR : 0 < R) {g : Tab → Tab}
    (hg : ∀ t ∈ grid p p q, (g t).corner ∈ corners p f)
    (hc : Codes c h) (hr : c.inRange (R*box p f) = true) (x : ℝ) :
    Represents (layer R x (C.weight P)) (readMoved R p f C g c)
      (form (layer R x (cornerWeight P p q f g)) h) := by
  have hb : 0 < box p f := by unfold box; positivity
  have d := degree_of_range hc hr (Nat.mul_pos hR hb)
  have k := (gather_codes (R := R) hC
    (G := fun t => blockPoly R (R*(g t).corner.place p f) h)
    fun t ht => cornerBlock_codes hc hr (hg t ht)).represents (layer R x (C.weight P))
  rw [gatherPoly_value hC hs hp hR (fun t _ => blockPoly_degree _ _ _)] at k
  rw [form_cornerWeight hg d]
  simp only [blockPoly_value] at k
  exact k

/-- The array for tests on the original polynomial. -/
theorem readFixed_represents {C : Classes} (hC : C.valid p q = true)
    (hs : Shape p q r P Q S) (hp : Odd p) {R K : ℕ} (hR : 0 < R) (hK : K ≤ R) {cs : ℕ → Packed}
    {hs' : ℕ → ℤ[X]} (hc : ∀ e < K, Codes (cs e) (hs' e))
    (hr : ∀ e < K, (cs e).inRange (box p p*1) = true) (x : ℝ) :
    Represents (layer R x (C.weight P))
      (readFixed R p C ((List.range K).map fun e => (cs e).lift (box p p*1)))
      (∑ e ∈ range K, x^e * form (spread p p (fixWeight P p p q)) (hs' e)) := by
  have hb : 0 < box p p*1 := by unfold box; positivity
  have k := (gather_codes (R := R) hC
    (F := fun t => sumWith (·+·) 0 (List.range ((List.range K).map
      fun e => (cs e).lift (box p p*1)).length) fun e => Packed.term e
        (forcedDigit p p (((List.range K).map fun e => (cs e).lift (box p p*1)).getD e 0) 0
          t.corner * (t.fac : ℤ))) (G := _)
    fun t ht => Codes.sum fun _ _ => Codes.term ..).represents (layer R x (C.weight P))
  rw [gatherPoly_value hC hs hp hR (fun t _ => ?_)] at k
  · refine (congrArg (Represents (layer R x (C.weight P)) (readFixed R p C _)) ?_).mp k
    have s : ∀ e ∈ range K, x^e * form (spread p p (fixWeight P p p q)) (hs' e) =
        ∑ t ∈ (grid p p q).toFinset, x^e * (((hs' e).coeff (t.corner.place p p) : ℝ) *
          (t.fac * realCoeff P t)) := by
      intro e he
      have he := mem_range.mp he
      rw [form_spread _ (degree_of_range (hc e he) (hr e he) hb), ← mul_sum]
      congr 1
      rw [← sum_fits p p q fun t => ((hs' e).coeff (t.corner.place p p) : ℝ) *
        (t.fac * realCoeff P t)]
      refine sum_congr rfl fun s _ => ?_
      rw [sum_range_one, mul_zero, add_zero, fixWeight]
      split
      · rfl
      · rw [mul_zero]
    rw [sum_congr rfl s, sum_comm]
    refine sum_congr rfl fun t ht => ?_
    rw [sumWith_range, eval₂_finsetSum, sum_mul, List.length_map, List.length_range]
    refine sum_congr rfl fun e he => ?_
    have he := mem_range.mp he
    obtain ⟨a,b,c,d⟩ := mem_corners.mp (corner_mem (List.mem_toFinset.mp ht))
    have g : ((List.range K).map fun e => (cs e).lift (box p p*1)).getD e 0 =
        (cs e).lift (box p p*1) := by simp [List.getD, he]
    rw [g, forcedDigit_eq, cornerDigit_eq (hc e he) (hr e he) one_pos a b c d, mul_zero, add_zero,
      eval₂_monomial]
    simp only [eq_intCast]
    push_cast
    ring
  · rw [sumWith_range]
    refine natDegree_sum_le_of_forall_le _ _ fun e he => (natDegree_monomial_le _).trans ?_
    have := mem_range.mp he
    rw [List.length_map, List.length_range] at this
    omega

end
end B26.Color
