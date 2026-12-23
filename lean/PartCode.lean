import ReadCode

/-!
# Independent parts of a certificate

A part contains some rows of some tests. It evaluates the pairings,
passes to the original polynomial and collects the result by symmetry
class. The result is one packed integer.
-/

namespace B26.Color
open Finset Polynomial Packed

abbrev TestRows := List (PackedTest × ℕ)

def totalCode (K : ℕ) (pair : Tab → Tab → Packed) (l : TestRows) (e : ℕ) : Packed :=
  sumWith (·+·) 0 l fun x => x.1.level K pair x.2 e

def movedCode (K L R p f δ : ℕ) (E : ℤ) (l : TestRows) : Packed :=
  moveCode R p f (cellCode p f L δ E
    ((List.range K).map fun e => (totalCode K (growCode p f) l e).lift (box p f*L)))

noncomputable section

/-- The value of one row, for given weights. -/
def rowValue (K : ℕ) (poly : Tab → Tab → ℤ[X]) (w : ℕ → ℝ) (x : ℝ) (r : PackedTest × ℕ) : ℝ :=
  ∑ e ∈ range K, x^e * form w (r.1.levelPoly K poly r.2 e)

def totalPoly (K : ℕ) (poly : Tab → Tab → ℤ[X]) (l : TestRows) (e : ℕ) : ℤ[X] :=
  sumWith (·+·) 0 l fun x => x.1.levelPoly K poly x.2 e

lemma totalCode_codes {K : ℕ} {pair : Tab → Tab → Packed} {poly : Tab → Tab → ℤ[X]}
    (h : ∀ a b, Codes (pair a b) (poly a b)) (l : TestRows) (e : ℕ) :
    Codes (totalCode K pair l e) (totalPoly K poly l e) :=
  Codes.sum fun _ _ => PackedTest.level_codes h ..

lemma totalPoly_value (K : ℕ) (poly : Tab → Tab → ℤ[X]) (w : ℕ → ℝ) (x : ℝ) (l : TestRows) :
    ∑ e ∈ range K, x^e * form w (totalPoly K poly l e) =
      sumWith (·+·) 0 l (rowValue K poly w x) := by
  induction l with
  | nil => simp [totalPoly, sumWith]
  | cons a l ih =>
    have e (e : ℕ) : totalPoly K poly (a::l) e =
        a.1.levelPoly K poly a.2 e + totalPoly K poly l e := rfl
    simp only [e, form_add, mul_add, sum_add_distrib, ih]
    rfl

variable {P Q S G : Poly Three} {p q r : ℕ}

/-- The array of moved coefficients has the same value. -/
theorem move_value {K L R f m n δ : ℕ} {E : ℤ} {g : Tab → Tab} (hm : (m:ℤ) = p+f+E+δ*n)
    (hR : 0 < R) (hK : 0 < K) (hKL : Room δ K L R)
    (ht : TransferredAll p q f m P G g)
    (hg : ∀ t ∈ grid p p q, (g t).corner ∈ corners p f)
    {cs : ℕ → Packed} {hs : ℕ → ℤ[X]} (hc : ∀ e < K, Codes (cs e) (hs e))
    (hr : ∀ e < K, (cs e).inRange (box p f*L) = true) (hL : 0 < L) :
    form (layer R (n:ℝ) (cornerWeight P p q f g)) (movePoly R p f (cellPoly p f L K δ E
      fun e l s => cornerDigit p f ((((List.range K).map
        fun e => (cs e).lift (box p f*L))).getD e 0) l s)) =
      ∑ e ∈ range K, (n:ℝ)^e * form (spread p f (growWeight G p f m)) (hs e) := by
  have hb : 0 < box p f*L := Nat.mul_pos (by unfold box; positivity) hL
  rw [movePoly_value hR fun s => cellPoly_degree hKL hR hK]
  have s : ∀ e ∈ range K, (n:ℝ)^e * form (spread p f (growWeight G p f m)) (hs e) =
      ∑ s ∈ corners p f, ∑ l ∈ range L, (n:ℝ)^e *
        (((hs e).coeff (s.place p f + box p f*l) : ℝ) * growWeight G p f m s l) := by
    intro e he
    have he := mem_range.mp he
    rw [form_spread _ (degree_of_range (hc e he) (hr e he) hb), mul_sum]
    simp only [mul_sum]
  rw [sum_congr rfl s, sum_comm]
  refine sum_congr rfl fun s hs' => ?_
  obtain ⟨a,b,c,d⟩ := mem_corners.mp hs'
  rw [sum_cornerWeight hg fun j => (((j.a.choose s.a * j.b.choose s.b) *
    (j.c.choose s.c * j.d.choose s.d) : ℕ) : ℝ)]
  have T := ht s
  have bin : ∑ t ∈ (grid p p q).toFinset, ((((g t).corner.a.choose s.a *
      (g t).corner.b.choose s.b) * ((g t).corner.c.choose s.c * (g t).corner.d.choose s.d) : ℕ)
        : ℝ) * realCoeff P t =
      ∑ t ∈ (grid p p q).toFinset, ((g t).binom s.tab : ℝ) * realCoeff P t := rfl
  rw [bin]
  by_cases i : s.inside p f = true
  · by_cases fit : s.Fits p f m
    · rw [if_pos fit] at T
      have w : (((s.fill p f m).w.c : ℕ) : ℤ) = E + s.size + δ*n := by
        have i' := Corner.inside_iff.mp i
        have k := fit.2
        simp only [Corner.fill, Corner.size] at k ⊢
        omega
      have v : (cellPoly p f L K δ E (fun e l s => cornerDigit p f ((((List.range K).map
          fun e => (cs e).lift (box p f*L))).getD e 0) l s) s).eval₂ (Int.castRingHom ℝ) (n:ℝ) =
          (-1)^s.size * (s.fill p f 0).dropFac * ∑ l ∈ range L,
            ((s.fill p f m).w.c.descFactorial l : ℝ) * ∑ e ∈ range K,
              ((hs e).coeff (s.place p f + box p f*l) : ℝ) * (n:ℝ)^e := by
        rw [cellPoly, if_pos i, eval₂_mul, eval₂_C, sumWith_range, eval₂_finsetSum]
        congr 1
        · simp only [eq_intCast]
          push_cast
          ring
        refine sum_congr rfl fun l hl => ?_
        have hl := mem_range.mp hl
        rw [eval₂_mul, fallPoly_value _ _ _ w, sumWith_range, eval₂_finsetSum]
        congr 1
        refine sum_congr rfl fun e he => ?_
        have he := mem_range.mp he
        have g : ((List.range K).map fun e => (cs e).lift (box p f*L)).getD e 0 =
            (cs e).lift (box p f*L) := by simp [List.getD, he]
        rw [eval₂_monomial, g, cornerDigit_eq (hc e he) (hr e he) hl a b c d]
        simp only [eq_intCast]
      have one : (-1:ℝ)^s.size * (-1)^s.size = 1 := by rw [← mul_pow]; norm_num
      have back : ∑ t ∈ (grid p p q).toFinset, ((g t).binom s.tab : ℝ) * realCoeff P t =
          (-1)^s.size * realCoeff G (s.fill p f m) := by
        rw [T, ← mul_assoc, one, one_mul]
      rw [v, back, sum_comm]
      have drop : (s.fill p f m).dropFac = (s.fill p f 0).dropFac := rfl
      calc
        _ = ((-1:ℝ)^s.size * (-1)^s.size) * ((s.fill p f 0).dropFac * (∑ l ∈ range L,
            ((s.fill p f m).w.c.descFactorial l : ℝ) * ∑ e ∈ range K,
              ((hs e).coeff (s.place p f + box p f*l) : ℝ) * (n:ℝ)^e) *
                realCoeff G (s.fill p f m)) := by ring
        _ = _ := by
          rw [one, one_mul, mul_sum, sum_mul]
          refine sum_congr rfl fun l _ => ?_
          rw [mul_sum, mul_sum, sum_mul]
          refine sum_congr rfl fun e _ => ?_
          rw [growWeight, if_pos fit, drop]
          push_cast
          ring
    · rw [if_neg fit, eq_comm, mul_eq_zero] at T
      have T := T.resolve_left (pow_ne_zero _ (by norm_num))
      rw [T, mul_zero, eq_comm]
      refine sum_eq_zero fun e _ => sum_eq_zero fun l _ => ?_
      rw [growWeight, if_neg fit, mul_zero, mul_zero]
  · have fit : ¬ s.Fits p f m := fun h => i h.1
    rw [cellPoly, if_neg i, eval₂_zero, zero_mul, eq_comm]
    refine sum_eq_zero fun e _ => sum_eq_zero fun l _ => ?_
    rw [growWeight, if_neg fit, mul_zero, mul_zero]


end
end B26.Color
