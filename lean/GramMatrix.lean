import GramCode
import TableRelations

/-!
# Positive matrices applied to the symmetric tensor test

The pairings of finitely many products of symmetric tensors form a
positive quadratic form. An integer matrix that is a product of a matrix
with its transpose, up to a diagonally dominant remainder, therefore has
a nonnegative entrywise sum against these pairings.
-/

namespace B26.Color
open Finset MvPolynomial
open scoped ComplexConjugate

lemma sumWith_range {β : Type} [AddCommMonoid β] (n : ℕ) (f : ℕ → β) :
    sumWith (·+·) 0 (List.range n) f = ∑ i ∈ range n, f i := by
  rw [sumWith_add, ← List.sum_toFinset _ List.nodup_range]
  congr 1
  ext
  simp

noncomputable section

/-- Pairing of two products of symmetric tensors. -/
def gramPair (P : Poly Three) (a b : Tab) : ℝ :=
  sumWith (·+·) 0 (tables a.u b.u) fun x =>
    sumWith (·+·) 0 (tables a.v b.v) fun y =>
      sumWith (·+·) 0 (tables a.w b.w) fun z =>
        (mixN x y z : ℝ) * realCoeff P (x+y+z)

lemma mixN_flip (x y z : Tab) : mixN x.flip y.flip z.flip = mixN x y z := by
  have e (t : Tab) : t.flip.fac = t.fac := by
    simp only [Tab.fac, Tab.flip, Row.fac]
    ring
  have s : x.flip+y.flip+z.flip = (x+y+z).flip := rfl
  unfold mixN
  rw [s, e, e, e, e]

lemma sum_flip (r s : Row) (f : Tab → ℝ) :
    sumWith (·+·) 0 (tables r s) f = sumWith (·+·) 0 (tables s r) fun t => f t.flip := by
  rw [sumWith_tables, sumWith_tables]
  have m {r s : Row} {t : Tab} (h : t ∈ (tables r s).toFinset) :
      t.flip ∈ (tables s r).toFinset := by
    rw [List.mem_toFinset, mem_tables] at h ⊢
    exact ⟨h.2,h.1⟩
  exact sum_bij' (fun t _ => t.flip) (fun t _ => t.flip) (fun _ => m) (fun _ => m)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

/-- Exchanging the two tests transposes every table. -/
lemma gramPair_symm {P : Poly Three} {p f d : ℕ} (hb : bidegree p f d P) (h : Hermitian P)
    {a b : Tab} (ha : a.cols = margins p f d) (hc : b.cols = margins p f d) :
    gramPair P a b = gramPair P b a := by
  have e : ∀ x ∈ tables b.u a.u, ∀ y ∈ tables b.v a.v, ∀ z ∈ tables b.w a.w,
      (mixN x.flip y.flip z.flip : ℝ) * realCoeff P (x.flip+y.flip+z.flip) =
        (mixN x y z : ℝ) * realCoeff P (x+y+z) := by
    intro x hx y hy z hz
    have s : x.flip+y.flip+z.flip = (x+y+z).flip := rfl
    rw [mixN_flip, s, Hermitian.flip_coeff hb h (entry_mem_grid hc ha hx hy hz)]
  have c {l : List Tab} {f g : Tab → ℝ} (h : ∀ x ∈ l, f x = g x) :
      sumWith (·+·) 0 l f = sumWith (·+·) 0 l g := by
    rw [sumWith_add, sumWith_add, List.map_congr_left h]
  calc
    gramPair P a b = sumWith (·+·) 0 (tables b.u a.u) fun x =>
        sumWith (·+·) 0 (tables b.v a.v) fun y => sumWith (·+·) 0 (tables b.w a.w) fun z =>
          (mixN x.flip y.flip z.flip : ℝ) * realCoeff P (x.flip+y.flip+z.flip) := by
      refine (sum_flip _ _ _).trans (c fun x _ => (sum_flip _ _ _).trans (c fun y _ => ?_))
      exact sum_flip _ _ _
    _ = gramPair P b a := c fun x hx => c fun y hy => c fun z hz => e x hx y hy z hz

/-- A quadratic form on the first n coordinates, not assumed symmetric. -/
def FormNonneg (n : ℕ) (V : ℕ → ℕ → ℝ) : Prop :=
  ∀ v : ℕ → ℝ, 0 ≤ ∑ i ∈ range n, ∑ j ∈ range n, v i * v j * V i j

theorem gramPair_form {P : Poly Three} (hp : Positive P) (r : Row) {n : ℕ} (f : ℕ → Tab)
    (hf : ∀ i < n, (f i).rows = r) : FormNonneg n (fun i j => gramPair P (f i) (f j)) := by
  intro v
  let g := fun i : Fin n => f i
  have h := hp ((triTest_pos r).pull g) (fun i => (v i : ℂ))
  simp only [applyForm, fischer_rsum, Complex.re_sum] at h
  rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range n, v i * v j * gramPair P (f i) (f j))]
  refine h.trans (le_of_eq (sum_congr rfl fun i _ => ?_))
  rw [← Fin.sum_univ_eq_sum_range (fun j => v i * v j * gramPair P (f i) (f j))]
  refine sum_congr rfl fun j _ => ?_
  have e := fischer_tri P r (g i) (g j) 1 1 (hf i i.isLt)
  simp only [Int.cast_one, map_one, mul_one, one_smul, one_mul, Int.cast_natCast] at e
  rw [fischer_smul, show (starRingEnd ℂ) (v i : ℂ) * (v j : ℂ) = ((v i * v j : ℝ) : ℂ) by simp,
    Complex.re_ofReal_mul]
  congr 1

variable {n m : ℕ} {V : ℕ → ℕ → ℝ}

/-- Diagonal dominance, with the diagonal entry counted on both sides. -/
lemma dominant_nonneg (E : ℕ → ℕ → ℝ) (hs : ∀ i < n, ∀ j < n, E i j = E j i)
    (hd : ∀ i < n, ∑ j ∈ range n, |E i j| ≤ 2 * E i i) (hV : FormNonneg n V) :
    0 ≤ ∑ i ∈ range n, ∑ j ∈ range n, E i j * V i j := by
  classical
  have diag (i : ℕ) (hi : i < n) : 0 ≤ V i i := by
    have h := hV (fun k => if k = i then 1 else 0)
    simpa [ite_mul, mul_ite, sum_ite_eq', hi] using h
  have two (i j : ℕ) (hi : i < n) (hj : j < n) (hij : i ≠ j) (s : ℝ) (hs : s*s = 1) :
      0 ≤ V i i + V j j + s * (V i j + V j i) := by
    have h := hV (fun k => (if k = i then 1 else 0) + if k = j then s else 0)
    simp only [add_mul, mul_add, sum_add_distrib, ite_mul, mul_ite, one_mul, zero_mul, mul_one,
      mul_zero, sum_ite_eq', mem_range, hi, hj, if_true] at h
    rw [hs, one_mul] at h
    linarith
  have ab (i j : ℕ) (hi : i < n) (hj : j < n) (hij : i ≠ j) :
      |V i j + V j i| ≤ V i i + V j j := by
    have a := two i j hi hj hij 1 (by norm_num)
    have b := two i j hi hj hij (-1) (by norm_num)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have ed (i : ℕ) (hi : i < n) : 0 ≤ E i i := by
    have h := (sum_nonneg fun j (_ : j ∈ range n) => abs_nonneg (E i j)).trans (hd i hi)
    linarith
  have key (i j : ℕ) (hi : i < n) (hj : j < n) :
      -(|E i j| * (V i i + V j j)) + (if i = j then 4 * (E i i * V i i) else 0) ≤
        E i j * (V i j + V j i) := by
    by_cases h : i = j
    · subst j
      rw [if_pos rfl, abs_of_nonneg (ed i hi)]
      linarith
    rw [if_neg h, add_zero]
    have a := abs_mul (E i j) (V i j + V j i)
    have b := neg_abs_le (E i j * (V i j + V j i))
    have c := mul_le_mul_of_nonneg_left (ab i j hi hj h) (abs_nonneg (E i j))
    linarith
  have flip : ∑ i ∈ range n, ∑ j ∈ range n, E i j * V j i =
      ∑ i ∈ range n, ∑ j ∈ range n, E i j * V i j := by
    rw [sum_comm]
    exact sum_congr rfl fun i hi => sum_congr rfl fun j hj => by
      rw [hs j (mem_range.mp hj) i (mem_range.mp hi)]
  have flipa : ∑ i ∈ range n, ∑ j ∈ range n, |E i j| * V j j =
      ∑ i ∈ range n, ∑ j ∈ range n, |E i j| * V i i := by
    rw [sum_comm]
    exact sum_congr rfl fun i hi => sum_congr rfl fun j hj => by
      rw [hs j (mem_range.mp hj) i (mem_range.mp hi)]
  have tot := sum_le_sum fun i (hi : i ∈ range n) => sum_le_sum fun j (hj : j ∈ range n) =>
    key i j (mem_range.mp hi) (mem_range.mp hj)
  simp only [mul_add, sum_add_distrib, sum_neg_distrib, neg_add] at tot
  rw [flip, flipa] at tot
  have dg : ∑ i ∈ range n, ∑ j ∈ range n, (if i = j then 4 * (E i i * V i i) else 0) =
      ∑ i ∈ range n, 4 * (E i i * V i i) :=
    sum_congr rfl fun i hi => by rw [sum_ite_eq, if_pos hi]
  rw [dg] at tot
  have low : ∑ i ∈ range n, ∑ j ∈ range n, |E i j| * V i i ≤
      ∑ i ∈ range n, 2 * (E i i * V i i) := by
    refine sum_le_sum fun i hi => ?_
    rw [← sum_mul]
    have h := mul_le_mul_of_nonneg_right (hd i (mem_range.mp hi)) (diag i (mem_range.mp hi))
    linarith
  have eq : ∑ i ∈ range n, 4 * (E i i * V i i) = 2 * ∑ i ∈ range n, 2 * (E i i * V i i) := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  linarith

lemma square_nonneg (L : ℕ → ℕ → ℝ) (hV : FormNonneg n V) :
    0 ≤ ∑ i ∈ range n, ∑ j ∈ range n, (∑ k ∈ range m, L i k * L j k) * V i j := by
  have h := sum_nonneg fun k (_ : k ∈ range m) => hV (fun i => L i k)
  refine h.trans (le_of_eq ?_)
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by rw [sum_mul]

lemma FormNonneg.pull (hV : FormNonneg n V) (U : ℕ → ℕ → ℝ) :
    FormNonneg m (fun k l => ∑ i ∈ range n, ∑ j ∈ range n, U k i * U l j * V i j) := by
  intro v
  refine (hV fun i => ∑ k ∈ range m, v k * U k i).trans (le_of_eq ?_)
  have e : ∀ i ∈ range n, ∀ j ∈ range n,
      (∑ k ∈ range m, v k * U k i) * (∑ k ∈ range m, v k * U k j) * V i j =
        ∑ k ∈ range m, ∑ l ∈ range m, v k * v l * (U k i * U l j * V i j) := by
    intro i _ j _
    rw [sum_mul_sum, sum_mul]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun l _ => by ring
  rw [sum_congr rfl fun i hi => sum_congr rfl fun j hj => e i hi j hj]
  simp only [mul_sum]
  calc
    _ = ∑ i ∈ range n, ∑ k ∈ range m, ∑ j ∈ range n, ∑ l ∈ range m,
        v k * v l * (U k i * U l j * V i j) := sum_congr rfl fun i _ => sum_comm
    _ = ∑ k ∈ range m, ∑ i ∈ range n, ∑ j ∈ range n, ∑ l ∈ range m,
        v k * v l * (U k i * U l j * V i j) := sum_comm
    _ = ∑ k ∈ range m, ∑ i ∈ range n, ∑ l ∈ range m, ∑ j ∈ range n,
        v k * v l * (U k i * U l j * V i j) :=
      sum_congr rfl fun k _ => sum_congr rfl fun i _ => sum_comm
    _ = _ := sum_congr rfl fun k _ => sum_comm

/-- The form used by the certificate: Y is a square plus a dominant
remainder, and Z is the product of Y with the change of coordinates U. -/
theorem certified_nonneg (Y L U Z : ℕ → ℕ → ℝ)
    (hs : ∀ i < m, ∀ j < m, Y i j = Y j i)
    (hd : ∀ i < m, ∑ j ∈ range m, |Y i j - ∑ k ∈ range m, L i k * L j k| ≤
      2 * (Y i i - ∑ k ∈ range m, L i k * L i k))
    (hz : ∀ k < m, ∀ j < n, Z k j = ∑ l ∈ range m, Y k l * U l j)
    (hV : FormNonneg n V) :
    0 ≤ ∑ i ∈ range n, ∑ j ∈ range n, (∑ k ∈ range m, U k i * Z k j) * V i j := by
  have hW := hV.pull (m := m) U
  have a := dominant_nonneg (fun i j => Y i j - ∑ k ∈ range m, L i k * L j k)
    (fun i hi j hj => by
      rw [hs i hi j hj]
      congr 1
      exact sum_congr rfl fun _ _ => mul_comm _ _) hd hW
  have b := square_nonneg (m := m) L hW
  have c := add_nonneg a b
  simp only [← sum_add_distrib, ← add_mul, sub_add_cancel] at c
  refine c.trans (le_of_eq ?_)
  have e : ∀ i ∈ range n, ∀ j ∈ range n, (∑ k ∈ range m, U k i * Z k j) * V i j =
      ∑ k ∈ range m, ∑ l ∈ range m, Y k l * (U k i * U l j * V i j) := by
    intro i _ j hj
    rw [sum_mul]
    refine sum_congr rfl fun k hk => ?_
    rw [hz k (mem_range.mp hk) j (mem_range.mp hj), mul_sum, sum_mul]
    exact sum_congr rfl fun l _ => by ring
  rw [sum_congr rfl fun i hi => sum_congr rfl fun j hj => e i hi j hj]
  simp only [mul_sum]
  symm
  calc
    _ = ∑ i ∈ range n, ∑ k ∈ range m, ∑ j ∈ range n, ∑ l ∈ range m,
        Y k l * (U k i * U l j * V i j) := sum_congr rfl fun i _ => sum_comm
    _ = ∑ k ∈ range m, ∑ i ∈ range n, ∑ j ∈ range n, ∑ l ∈ range m,
        Y k l * (U k i * U l j * V i j) := sum_comm
    _ = ∑ k ∈ range m, ∑ i ∈ range n, ∑ l ∈ range m, ∑ j ∈ range n,
        Y k l * (U k i * U l j * V i j) :=
      sum_congr rfl fun k _ => sum_congr rfl fun i _ => sum_comm
    _ = _ := sum_congr rfl fun k _ => sum_comm

end
end B26.Color
