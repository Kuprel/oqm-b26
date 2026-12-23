import MoveCode
import TableRelations
import PairValue

/-!
# One representative for each symmetry class

Transposition and exchange of the first two columns generate eight
versions of a table. A list gives the class of each table and the sign
relative to a representative. If a table has the same version with both
signs, its coefficient is zero. The list is data and is checked once.
-/

namespace B26.Color
open Finset Polynomial Packed

/-- The versions of a table with their signs. -/
def version : ℕ → Tab → Tab × ℤ
  | 0, t => (t,1)
  | 1, t => (t.changeCols,-1)
  | 2, t => (t.flip,1)
  | 3, t => (t.changeCols.flip,-1)
  | 4, t => (t.flip.changeCols,-1)
  | 5, t => (t.changeCols.flip.changeCols,1)
  | 6, t => (t.flip.changeCols.flip,-1)
  | _, t => (t.flip.changeCols.flip.changeCols,1)

/-- An entry contains a table, its sign and the position of its class.
The two versions prove that the entry is correct. -/
structure Classes where
  reps : List Tab
  entries : List (Tab × ℤ × ℕ)
  paths : List (ℕ × ℕ)

namespace Classes

def rep (C : Classes) (s : ℕ) : Tab := C.reps.getD s 0

def correct (C : Classes) (x : (Tab × ℤ × ℕ) × (ℕ × ℕ)) : Bool :=
  let a := version x.2.1 x.1.1
  bif decide (x.1.2.1 = 0) then
    let b := version x.2.2 x.1.1
    decide (a.1 = b.1) && !decide (a.2 = b.2)
  else decide (a.1 = C.rep x.1.2.2) && decide (a.2 = x.1.2.1)

def valid (p q : ℕ) (C : Classes) : Bool :=
  decide (C.entries.map Prod.fst = grid p p q) && decide (C.entries.length = C.paths.length) &&
    (C.entries.zip C.paths).all C.correct

end Classes

/-- Collect a polynomial for each table at the position of its class. -/
def gather (R : ℕ) (C : Classes) (F : Tab → Packed) : Packed :=
  sumWith (·+·) 0 C.entries fun x =>
    bif decide (x.2.1 = 0) then 0 else (F x.1).mul (Packed.term (R*x.2.2) x.2.1)

noncomputable section

/-- The coefficients of the representatives. -/
def Classes.weight (C : Classes) (P : Poly Three) (s : ℕ) : ℝ := realCoeff P (C.rep s)

variable {P Q S : Poly Three} {p q r : ℕ} {t : Tab}

lemma version_value (h : Shape p q r P Q S) (hp : Odd p) (ht : t ∈ grid p p q) (k : ℕ) :
    realCoeff P t = (version k t).2 * realCoeff P (version k t).1 := by
  have c {t : Tab} (ht : t ∈ grid p p q) : realCoeff P t = -realCoeff P t.changeCols := by
    rw [h.cols_coeff hp ht, neg_neg]
  have f {t : Tab} (ht : t ∈ grid p p q) : realCoeff P t = realCoeff P t.flip :=
    (h.flip_coeff ht).symm
  have hc := changeCols_grid ht
  have hf := flip_grid ht
  have hcf := flip_grid hc
  have hfc := changeCols_grid hf
  have hfcf := flip_grid hfc
  match k with
  | 0 => simp [version]
  | 1 => simpa [version] using c ht
  | 2 => simpa [version] using f ht
  | 3 => simpa [version] using (c ht).trans (congrArg Neg.neg (f hc))
  | 4 => simpa [version] using (f ht).trans (c hf)
  | 5 => simpa [version] using (c ht).trans (congrArg Neg.neg ((f hc).trans (c hcf)))
  | 6 => simpa [version] using (f ht).trans ((c hf).trans (congrArg Neg.neg (f hfc)))
  | k+7 =>
    simpa [version] using
      (f ht).trans ((c hf).trans (congrArg Neg.neg ((f hfc).trans (c hfcf))))

lemma Classes.entry_value {C : Classes} (hC : C.valid p q = true) (h : Shape p q r P Q S)
    (hp : Odd p) {x : Tab × ℤ × ℕ} (hx : x ∈ C.entries) :
    realCoeff P x.1 = x.2.1 * C.weight P x.2.2 := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hC
  obtain ⟨⟨hg,hl⟩,hc⟩ := hC
  have ht : x.1 ∈ grid p p q := hg ▸ List.mem_map_of_mem hx
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hx
  have hz : (C.entries[i],C.paths[i]'(hl ▸ hi)) ∈ C.entries.zip C.paths := by
    rw [← List.getElem_zip (h := by simpa [← hl] using hi)]
    exact List.getElem_mem _
  have k := hc _ hz
  have a := version_value h hp ht (C.paths[i]'(hl ▸ hi)).1
  have b := version_value h hp ht (C.paths[i]'(hl ▸ hi)).2
  unfold correct at k
  dsimp only at k
  by_cases z : C.entries[i].2.1 = 0
  · simp only [z, decide_true, cond_true, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', decide_eq_false_iff_not] at k
    have d := a.symm.trans b
    rw [k.1, ← sub_eq_zero, ← sub_mul] at d
    have v : realCoeff P (version (C.paths[i]'(hl ▸ hi)).2 C.entries[i].1).1 = 0 := by
      rcases mul_eq_zero.mp d with d|d
      · exact (k.2 (by exact_mod_cast sub_eq_zero.mp d)).elim
      · exact d
    rw [b, v, z]
    simp
  · simp only [z, decide_false, cond_false, Bool.and_eq_true, decide_eq_true_eq] at k
    rw [a, k.1, k.2]
    rfl

def gatherPoly (R : ℕ) (C : Classes) (F : Tab → ℤ[X]) : ℤ[X] :=
  sumWith (·+·) 0 C.entries fun x =>
    if x.2.1 = 0 then 0 else F x.1 * monomial (R*x.2.2+0) x.2.1

lemma gather_codes {R : ℕ} {C : Classes} (hC : C.valid p q = true) {F : Tab → Packed}
    {G : Tab → ℤ[X]} (h : ∀ t ∈ grid p p q, Codes (F t) (G t)) :
    Codes (gather R C F) (gatherPoly R C G) := by
  simp only [Classes.valid, Bool.and_eq_true, decide_eq_true_eq] at hC
  refine Codes.sum fun x hx => ?_
  have ht : x.1 ∈ grid p p q := hC.1.1 ▸ List.mem_map_of_mem hx
  by_cases z : x.2.1 = 0
  · simpa [z] using Codes.zero
  · simpa [z] using (h _ ht).mul (Codes.term (R*x.2.2) x.2.1)

/-- The weights of the representatives give the value of the original sum. -/
lemma gatherPoly_value {C : Classes} (hC : C.valid p q = true) (h : Shape p q r P Q S)
    (hp : Odd p) {R : ℕ} (hR : 0 < R) {G : Tab → ℤ[X]}
    (hG : ∀ t ∈ grid p p q, (G t).natDegree ≤ R-1) (x : ℝ) :
    form (layer R x (C.weight P)) (gatherPoly R C G) = ∑ t ∈ (grid p p q).toFinset,
      (G t).eval₂ (Int.castRingHom ℝ) x * realCoeff P t := by
  have hC' := hC
  simp only [Classes.valid, Bool.and_eq_true, decide_eq_true_eq] at hC'
  rw [gatherPoly, form_sum, List.sum_toFinset _ (show (grid p p q).Nodup from tables_nodup ..),
    ← hC'.1.1, List.map_map, ← sumWith_add]
  refine sumWith_congr (β := ℝ) fun y hy => ?_
  have ht : y.1 ∈ grid p p q := hC'.1.1 ▸ List.mem_map_of_mem hy
  have e := Classes.entry_value hC h hp hy
  dsimp only [Function.comp]
  rw [e]
  split
  next z => simp [z]
  next z =>
    rw [form_layer_mul (hG _ ht) (e := 0) (by omega) rfl]
    ring

end
end B26.Color
