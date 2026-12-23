import PartCode
import FiveGap

/-!
# From packed arrays to the bound for all sizes

The arrays of all parts add up to the array of the averaged gap, a
positive multiple of U minus V times the value. The parameter n is half
the number of extra holes, so one identity covers every size.
-/

namespace B26.Color
open Finset Polynomial Packed

/-- A computed array is equal to the given integer and has small digits. -/
def fits (B : ℕ) (a : Packed) (o : ℤ) : Bool := decide (a.code = o) && a.bound.ble B

def coefCode (l : Coef) : Packed :=
  sumWith (·+·) 0 (List.range l.length) fun e => Packed.term e (l.getD e 0)

/-- The coefficient of a table in the averaged gap. -/
def gapTerm (U V : Coef) (α : List Coef) (t : Tab) : Coef :=
  Coef.times (α.getD t.v.a [])
    (Coef.plus (Coef.smul (FourHoles.separate t) U) (Coef.smul (-FourHoles.merged t) V))

def gapArray (R : ℕ) (C : Classes) (U V : Coef) (α : List Coef) : Packed :=
  gather R C fun t => coefCode (gapTerm U V α t)

def multipliers (α : List Coef) : Bool :=
  (α.all fun p => p.all fun z => decide (0 ≤ z)) && decide (0 < (α.getD 0 []).getD 0 0)

noncomputable section

def coefPoly (l : Coef) : ℤ[X] :=
  sumWith (·+·) 0 (List.range l.length) fun e => monomial e (l.getD e 0)

lemma coefCode_codes (l : Coef) : Codes (coefCode l) (coefPoly l) :=
  Codes.sum fun _ _ => Codes.term ..

lemma coef_sum (l : Coef) (x : ℝ) :
    Coef.at' x l = ∑ e ∈ range l.length, (l.getD e 0 : ℝ) * x^e := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [Coef.at_cons, ih, List.length_cons, sum_range_succ', mul_sum, add_comm]
    simp only [List.getD_cons_zero, List.getD_cons_succ, pow_zero, mul_one]
    congr 1
    exact sum_congr rfl fun e _ => by rw [pow_succ]; ring

lemma coefPoly_value (l : Coef) (x : ℝ) :
    (coefPoly l).eval₂ (Int.castRingHom ℝ) x = Coef.at' x l := by
  rw [coefPoly, sumWith_range, eval₂_finsetSum, coef_sum]
  simp only [eval₂_monomial, eq_intCast]

lemma coefPoly_degree {l : Coef} {R : ℕ} (h : l.length ≤ R) : (coefPoly l).natDegree ≤ R-1 := by
  rw [coefPoly, sumWith_range]
  refine natDegree_sum_le_of_forall_le _ _ fun e he => (natDegree_monomial_le _).trans ?_
  have := mem_range.mp he
  omega

variable {P Q S : Poly Three} {p q r : ℕ} {c : ℕ → ℝ} {F : ℝ}

lemma gapArray_represents {C : Classes} (hC : C.valid p q = true) (h : Shape p q r P Q S)
    (hp : Odd p)
    (hc : Moments p P c) (hd : MergedMoments p P (fun k => F * c k)) {R : ℕ} (hR : 0 < R)
    {U V : Coef} {α : List Coef}
    (hl : ((grid p p q).all fun t => (gapTerm U V α t).length.ble R) = true) (x : ℝ) :
    Represents (layer R x (C.weight P)) (gapArray R C U V α) (∑ k ∈ range (p+1),
      Coef.at' x (α.getD k []) * c k * (Coef.at' x U - Coef.at' x V * F)) := by
  have a := (gather_codes (R := R) hC (G := fun t => coefPoly (gapTerm U V α t))
    fun t _ => coefCode_codes (gapTerm U V α t)).represents (layer R x (C.weight P))
  rw [gatherPoly_value hC h hp hR fun t ht => coefPoly_degree
    (Nat.le_of_ble_eq_true (List.all_eq_true.mp hl t ht))] at a
  simp only [coefPoly_value] at a
  refine (congrArg (Represents _ _) ?_).mp a
  have s1 : ∀ k ∈ range (p+1), Coef.at' x (α.getD k []) * c k *
      (Coef.at' x U - Coef.at' x V * F) =
      ∑ t ∈ (grid p p q).toFinset, if k = t.v.a then
        Coef.at' x (gapTerm U V α t) * realCoeff P t else 0 := by
    intro k hk
    have u := FourHoles.coeff_moment h probe FourHoles.separate
      FourHoles.separate_power hc.2.2 hk
    have v := FourHoles.coeff_moment h (fun z => mm (probe z) link) FourHoles.merged
      FourHoles.merged_power hd hk
    calc
      _ = Coef.at' x (α.getD k []) * (Coef.at' x U * c k - Coef.at' x V * (F * c k)) := by ring
      _ = _ := by
        rw [v, u, mul_sum, mul_sum, ← sum_sub_distrib, mul_sum]
        refine sum_congr rfl fun t _ => ?_
        split
        next hk =>
          subst hk
          rw [gapTerm, Coef.at_times, Coef.at_plus, Coef.at_smul, Coef.at_smul]
          push_cast
          ring
        next => ring
  rw [sum_congr rfl s1, sum_comm]
  refine sum_congr rfl fun t ht => ?_
  have hv := (mem_grid_iff.mp (List.mem_toFinset.mp ht)).2.1
  have hv' := (mem_grid_iff.mp (List.mem_toFinset.mp ht)).1.2.1
  rw [sum_ite_eq', if_pos (mem_range.mpr (by omega))]

lemma multipliers_nonneg {α : List Coef} (h : multipliers α = true) (n k : ℕ) :
    0 ≤ Coef.at' (n:ℝ) (α.getD k []) := by
  simp only [multipliers, Bool.and_eq_true] at h
  by_cases hk : k < α.length
  · have e : α.getD k [] = α[k] := by simp [List.getD, hk]
    rw [e]
    exact Coef.at_nonneg (Nat.cast_nonneg n) (List.all_eq_true.mp h.1 _ (List.getElem_mem hk))
  · have e : α.getD k [] = [] := by simp [List.getD, Nat.le_of_not_lt hk]
    rw [e]
    rfl

lemma multipliers_pos {α : List Coef} (h : multipliers α = true) (n : ℕ) :
    0 < Coef.at' (n:ℝ) (α.getD 0 []) := by
  simp only [multipliers, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h,p⟩ := h
  rcases α with _|⟨q,α⟩
  · simp at p
  simp only [List.getD_cons_zero] at p ⊢
  rcases q with _|⟨z,q⟩
  · simp at p
  simp only [List.getD_cons_zero] at p
  have hq := List.all_eq_true.mp h (z::q) List.mem_cons_self
  simp only [List.all_cons, Bool.and_eq_true] at hq
  have a : 0 ≤ Coef.at' (n:ℝ) q := Coef.at_nonneg (Nat.cast_nonneg n) hq.2
  have b : (0:ℝ) < z := by exact_mod_cast p
  rw [Coef.at_cons]
  positivity

lemma fits_represents {w : ℕ → ℝ} {B : ℕ} {a : Packed} {o : ℤ} {x : ℝ}
    (h : Represents w a x) (hf : fits B a o = true) : Represents w ⟨o,B⟩ x := by
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at hf
  obtain ⟨f,h1,h2,h3⟩ := h
  exact ⟨f,h1.trans hf.1,h2,fun i => (h3 i).trans (Nat.le_of_ble_eq_true hf.2)⟩

end
end B26.Color
