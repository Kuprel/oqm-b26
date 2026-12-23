import FamilyBound

/-!
# Corners that cannot be filled

For few holes some corners extend to no table with the given margins.
Their transformed coefficient is zero. A certificate for a fixed number
of holes may add any multiples of these values.
-/

namespace B26.Color
open Finset Polynomial Packed

/-- Multiples of the values at empty corners, and the computed array. -/
structure EmptyPart where
  cells : List (Corner × ℤ)
  code : ℤ

def emptyCell (l : List (Corner × ℤ)) (s : Corner) : Packed :=
  sumWith (·+·) 0 l fun x => Packed.term 0 (bif decide (x.1 = s) then x.2 else 0)

def emptyPart (B R p f m : ℕ) (C : Classes) (g : Tab → Tab) (l : EmptyPart) : Bool :=
  l.cells.all (fun x => !decide (x.1.Fits p f m)) &&
    (moveCode R p f (emptyCell l.cells)).inRange (R*box p f) &&
    fits B (readMoved R p f C g (moveCode R p f (emptyCell l.cells))) l.code

def emptySum (B : ℕ) (l : List EmptyPart) : Packed := sumWith (·+·) 0 l fun a => ⟨a.code,B⟩

noncomputable section

def emptyPoly (l : List (Corner × ℤ)) (s : Corner) : ℤ[X] :=
  sumWith (·+·) 0 l fun x => monomial 0 (bif decide (x.1 = s) then x.2 else 0)

lemma emptyCell_codes (l : List (Corner × ℤ)) (s : Corner) :
    Codes (emptyCell l s) (emptyPoly l s) := Codes.sum fun _ _ => Codes.term ..

lemma emptyPoly_degree (l : List (Corner × ℤ)) (s : Corner) : (emptyPoly l s).natDegree = 0 := by
  induction l with
  | nil => exact natDegree_zero
  | cons a l ih =>
    refine Nat.le_zero.mp (natDegree_add_le_of_degree_le (natDegree_monomial_le _) ih.le)

lemma emptyPoly_none {l : List (Corner × ℤ)} {s : Corner} (h : ∀ x ∈ l, x.1 ≠ s) :
    emptyPoly l s = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e : emptyPoly (a::l) s = monomial 0 (bif decide (a.1 = s) then a.2 else 0) +
      emptyPoly l s := rfl
    rw [e, ih fun x hx => h x (List.mem_cons_of_mem _ hx),
      decide_eq_false (h a List.mem_cons_self)]
    simp

variable {P Q S G : Poly Three} {p q r R B : ℕ}

lemma emptyPart_represents {C : Classes} (hC : C.valid p q = true) (h : Shape p q r P Q S)
    (hp : Odd p) (hR : 0 < R) {f m : ℕ} {g : Tab → Tab} (ht : TransferredAll p q f m P G g)
    (hg : ∀ t ∈ grid p p q, (g t).corner ∈ corners p f) {l : EmptyPart}
    (hl : emptyPart B R p f m C g l = true) (x : ℝ) :
    Represents (layer R x (C.weight P)) ⟨l.code,B⟩ 0 := by
  simp only [emptyPart, Bool.and_eq_true, List.all_eq_true] at hl
  obtain ⟨⟨h1,h2⟩,h3⟩ := hl
  have z : form (layer R x (cornerWeight P p q f g)) (movePoly R p f (emptyPoly l.cells)) = 0 := by
    rw [movePoly_value hR fun s => (emptyPoly_degree _ _).le.trans (Nat.zero_le _)]
    refine sum_eq_zero fun s _ => ?_
    by_cases k : ∃ x ∈ l.cells, x.1 = s
    · obtain ⟨y,hy,rfl⟩ := k
      have fit : ¬ y.1.Fits p f m := by simpa using h1 y hy
      have T := ht y.1
      rw [if_neg fit, eq_comm, mul_eq_zero] at T
      have T := T.resolve_left (pow_ne_zero _ (by norm_num))
      rw [sum_cornerWeight hg fun j => (((j.a.choose y.1.a * j.b.choose y.1.b) *
        (j.c.choose y.1.c * j.d.choose y.1.d) : ℕ) : ℝ)]
      exact mul_eq_zero_of_right _ T
    · rw [emptyPoly_none fun x hx e => k ⟨x,hx,e⟩, eval₂_zero, zero_mul]
  have k := readMoved_represents hC h hp hR hg (moveCode_codes R p f (emptyCell_codes l.cells))
    h2 x
  rw [z] at k
  exact fits_represents k h3

lemma emptySum_represents {w : ℕ → ℝ} {l : List EmptyPart}
    (h : ∀ a ∈ l, Represents w ⟨a.code,B⟩ 0) : Represents w (emptySum B l) 0 := by
  have k := Packed.sumWith_rep (g := fun _ => (0:ℝ)) h
  have z : sumWith (·+·) 0 l (fun _ => (0:ℝ)) = 0 := by simp [sumWith_add]
  rwa [z] at k

variable {K L : ℕ} {F : ℝ}

/-- Checked parts prove the bound for a fixed number of holes. -/
theorem fixed_le {C : Classes} (hC : C.valid p q = true) {r₀ n : ℕ}
    (h : Feasible p q (r₀+0*n) P Q S F) (hp : Odd p) (hq : Odd q)
    (hR : 0 < R) (hK : 0 < K) (hL : 0 < L) (hKL : Room 0 K L R)
    {T T' T'' : List PackedTest} {l l' l'' : List Part} {e e' : List EmptyPart}
    (valid : ∀ a ∈ T, a.valid K = true ∧ a.shaped p p q = true)
    (valid' : ∀ a ∈ T', a.valid K = true ∧ a.shaped p p (p+r₀) = true)
    (valid'' : ∀ a ∈ T'', a.valid K = true ∧ a.shaped p q (q+r₀) = true)
    (cov : covers l T) (cov' : covers l' T') (cov'' : covers l'' T'')
    (hl : ∀ a ∈ l, fixedPart B K R p C a = true)
    (hl' : ∀ a ∈ l', movedPart B K L R p p 0 C id (r₀-p) a = true)
    (hl'' : ∀ a ∈ l'', movedPart B K L R p q 0 C Tab.rot (r₀-p) a = true)
    (he : ∀ a ∈ e, emptyPart B R p p (p+r₀) C id a = true)
    (he' : ∀ a ∈ e', emptyPart B R p q (q+r₀) C Tab.rot a = true)
    {U V : Coef} {α : List Coef} (hα : multipliers α = true)
    (small : ((grid p p q).all fun t => (gapTerm U V α t).length.ble R) = true)
    (total : agrees (partSum B l + partSum B l' + partSum B l'' + (emptySum B e + emptySum B e'))
      (gapArray R C U V α) = true) :
    Coef.at' (n:ℝ) V * F ≤ Coef.at' (n:ℝ) U := by
  have z : r₀+0*n = r₀ := by omega
  have t := h.toShape.transferAllQ hp
  have t' := h.toShape.transferAllS hp hq
  rw [z] at t t'
  have a := emptySum_represents fun a ha =>
    emptyPart_represents hC h.toShape hp hR t (fun t ht => corner_mem ht) (he a ha) (n:ℝ)
  have a' := emptySum_represents fun a ha =>
    emptyPart_represents hC h.toShape hp hR t' (fun t ht => by
      have k := mem_grid_iff.mp ht
      rw [mem_corners]
      change t.u.a ≤ p ∧ t.u.c ≤ q ∧ t.w.a ≤ q ∧ t.w.c ≤ q
      omega) (he' a ha) (n:ℝ)
  have b := a.add a'
  rw [add_zero] at b
  exact family_le_add hC h hp hq hR hK hL hKL valid valid' valid'' cov cov' cov'' hl hl' hl'' hα
    small b total

end
end B26.Color
