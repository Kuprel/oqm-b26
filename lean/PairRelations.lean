import LinkedReadings
import ParityCertificate

/-!
# Linear relations among the overlaps

The self moments of y are symmetric, the overlaps with one particle add up
to the degree of y, and y has no full overlap with either partner. All
follow from relations between the tables of the companion polynomial.
-/

namespace B26.Color
open Finset B26.Fock Packed Ladder

/-- Two integer combinations of table coefficients with equal arrays. -/
def same (C : Classes) (u v : Tab → ℤ) : Bool := agrees (weightArray C u) (weightArray C v)

noncomputable section

variable {p q r : ℕ} {C : Classes}

lemma Classes.Fits.same {P : Poly Three} (hC : C.Fits p r P)
    {u v : Tab → ℤ} (e : Color.same C u v = true) : pairing p r P u = pairing p r P v := by
  simp only [Color.same, agrees, Bool.and_eq_true, decide_eq_true_eq] at e
  exact (hC.represents u).eq (hC.represents v) e.1 e.2

lemma pairing_same {P Q S : Poly Three} (hC : C.valid p r = true) (hp : Odd p)
    (h : Shape p r q P Q S) {u v : Tab → ℤ} (e : same C u v = true) :
    pairing p r P u = pairing p r P v :=
  (Classes.fits_odd hC h hp).same e

lemma pairing_zero (P : Poly Three) : pairing p r P (fun _ => 0) = 0 := by
  simp [pairing]

lemma pairing_add (P : Poly Three) (u v : Tab → ℤ) :
    pairing p r P (fun t => u t + v t) = pairing p r P u + pairing p r P v := by
  simp [pairing, add_mul, sum_add_distrib]

lemma pairing_mul (P : Poly Three) (c : ℤ) (u : Tab → ℤ) :
    pairing p r P (fun t => c * u t) = c * pairing p r P u := by
  simp [pairing, mul_assoc, mul_sum]

variable {ι : Type} [LinearOrder ι] [Fintype ι] {x y : State ι}

lemma trace_zero {u v : State ι} (hu : Degree q u) :
    traceMoment q 0 u v = Fock.sq u * Fock.sq v := by
  rw [traceMoment, Nat.sub_zero, ordered_full hu]
  field_simp

/-- Four checks on tables give all linear relations between the overlaps. -/
theorem overlap_relations (hC : C.valid p r = true) (hp : Odd p) (h : Maximizes p q y x)
    (hd : Fintype.card ι = p+q+r) (hF : 0 < Fock.sq (wedge y x))
    (mirror : ∀ k < p+1, same C (readSelf k) (readSelf (p-k)) = true)
    (full : same C (readCorner p p) (fun _ => 0) = true)
    (full' : same C (readMixedMerged p) (fun _ => 0) = true)
    (count : same C (fun t => readSelfMerged 1 t + readCorner p 1 t + readMixedMerged 1 t)
      (fun t => (p:ℤ) * readSelfMerged 0 t) = true) :
    let F := Fock.sq (wedge y x)
    let h' := fun k => traceMoment p k y y
    let a := fun k => traceMoment p k y x
    let b := fun k => traceMoment p k y (third x y)
    (h' 0 = 1 ∧ ∀ k < p+1, h' k = h' (p-k)) ∧
    (a 0 = 1 ∧ a p = 0 ∧ F = ∑ k ∈ range (p+1), (-1:ℝ)^k * a k) ∧
    b 0 = 1 ∧ b p = 0 ∧ F = ∑ k ∈ range (p+1), (-1:ℝ)^k * b k ∧ b 1 = p - a 1 - h' 1 := by
  intro F h' a b
  obtain ⟨g,eF⟩ := companion h hd hF
  have s : Shape p r q (orbit y y (third x y)) _ _ := orbit_shape g.dx g.dy g.nx g.ny (by omega)
  have ones : 1 < p+1 := Nat.lt_succ_of_le hp.pos
  have r' {k : ℕ} (hk : k < p+1) := second_readings h hd hF hk
  have h0 : h' 0 = 1 := by simp only [h']; rw [trace_zero h.dx, h.nx, one_mul]
  have a0 : a 0 = 1 := by simp only [a]; rw [trace_zero h.dx, h.nx, h.ny, one_mul]
  have b0 : b 0 = 1 := by simp only [b]; rw [trace_zero h.dx, h.nx, g.ny, one_mul]
  have hs (k : ℕ) (hk : k < p+1) : h' k = h' (p-k) := by
    simp only [h']
    rw [(r' hk).1, (r' (k := p-k) (by omega)).1, pairing_same hC hp s (mirror k hk)]
  have az : a p = 0 := by
    have e : F * a p = 0 := by
      simp only [F, a]
      rw [(r' p.lt_succ_self).2.2.2.2, pairing_same hC hp s full, pairing_zero]
    exact (mul_eq_zero.mp e).resolve_left hF.ne'
  have bz : b p = 0 := by
    have e : F * b p = 0 := by
      simp only [F, b]
      rw [(r' p.lt_succ_self).2.2.2.1, pairing_same hC hp s full', pairing_zero]
    exact (mul_eq_zero.mp e).resolve_left hF.ne'
  have one : b 1 = p - a 1 - h' 1 := by
    have e := pairing_same hC hp s count
    rw [pairing_add, pairing_add, pairing_mul, ← (r' (k := 1) ones).2.1,
      ← (r' (k := 0) p.succ_pos).2.1, ← (r' (k := 1) ones).2.2.2.2,
      ← (r' (k := 1) ones).2.2.2.1] at e
    change F * h' 1 + F * a 1 + F * b 1 = ((p:ℤ):ℝ) * (F * h' 0) at e
    rw [h0, Int.cast_natCast] at e
    refine mul_left_cancel₀ hF.ne' ?_
    change F * b 1 = F * (p - a 1 - h' 1)
    linear_combination e
  obtain ⟨m,rfl⟩ : ∃ m, p = m+1 := ⟨p-1, by have := hp.pos; omega⟩
  exact ⟨⟨h0, hs⟩, ⟨a0, az, trace_wedge h.dx x⟩, b0, bz,
    eF.symm.trans (trace_wedge h.dx (third x y)), one⟩

end
end B26.Color
