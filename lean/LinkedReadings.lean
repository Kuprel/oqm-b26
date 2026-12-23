import Curves

/-!
# Readings for a maximizing pair

Both polynomials of a maximizing pair (y,x) and its companion (y,z) give
the same overlaps, some of them multiplied by the attained value.
-/

namespace B26.Color
open Finset B26.Fock
noncomputable section

variable {ι : Type} [LinearOrder ι] [Fintype ι] {x y z : State ι}

lemma curve_self {p : ℕ} (hy : Degree p y) {w : State ι} (nw : Fock.sq w = 1) {r : ℕ}
    (hd : Fintype.card ι = p+r) (t : ℂ) : evaluate (probe t) (orbit y y w) =
      ∑ k ∈ range (p+1), (Ladder.traceMoment p k y y : ℂ) * t^k :=
  probe_trace hy hy nw hd t

lemma curve_mixed {p : ℕ} (hy : Degree p y) (ny : Fock.sq y = 1) {q r : ℕ} (hx : Degree q x)
    (hd : Fintype.card ι = q+r) (t : ℂ) : evaluate (outerProbe t) (orbit y y x) =
      ∑ k ∈ range (p+1), (Ladder.traceMoment p k y x : ℂ) * t^k := by
  rw [outer_rotate, evaluate_rotate hy hx]
  exact probe_trace hy hx ny hd t

lemma scaled_sum (n : ℕ) (F : ℝ) (c : ℕ → ℝ) (t : ℂ) :
    (F : ℂ) * ∑ k ∈ range n, (c k : ℂ) * t^k = ∑ k ∈ range n, ((F * c k : ℝ) : ℂ) * t^k := by
  rw [mul_sum]
  exact sum_congr rfl fun k _ => by push_cast; ring

lemma curve_self_merged {p q r : ℕ} (h : Maximizes p q y x) (hd : Fintype.card ι = p+r) (t : ℂ) :
    evaluate (mm (probe t) link) (orbit y y x) =
      ∑ k ∈ range (p+1), ((Fock.sq (wedge y x) * Ladder.traceMoment p k y y : ℝ) : ℂ) * t^k := by
  have e := h.mix (adj (probe t))
  rw [probe_two] at e
  rw [e, curve_self h.dx h.ny hd, scaled_sum]

lemma curve_mixed_merged {p q r : ℕ} (h : Maximizes p q y x) (hd : Fintype.card ι = q+r) (t : ℂ) :
    evaluate (rotate (mm (probe t) link)) (orbit y y x) =
      ∑ k ∈ range (p+1), ((Fock.sq (wedge y x) * Ladder.traceMoment p k y x : ℝ) : ℂ) * t^k := by
  have e := h.mix_other (adj (probe t))
  rw [probe_two] at e
  rw [e, ← outer_rotate, curve_mixed h.dx h.nx h.dy hd, scaled_sum]

lemma merged_last (t : ℂ) : (mm (probe t) link) 2 2 = 1 := by
  simp [probe, rotate, mm, adj, pivot, s23, eye, shear, link]

lemma rotated_last (t : ℂ) : (rotate (mm (probe t) link)) 2 2 = 1 := by
  simp [probe, rotate, mm, adj, pivot, s23, eye, shear, link]

/-- Combination of table coefficients with integer weights. -/
def pairing (p q : ℕ) (P : Poly Three) (u : Tab → ℤ) : ℝ :=
  ∑ t ∈ (grid p p q).toFinset, (u t : ℝ) * realCoeff P t

variable {p q r : ℕ} (hp : Odd p) (h : Maximizes p q y x) (hd : Fintype.card ι = p+q+r)
  (hF : 0 < Fock.sq (wedge y x))
include h hd hF

/-- The companion pair of a maximizing pair. -/
lemma companion : Maximizes p r y (third x y) ∧ Fock.sq (wedge y (third x y)) = Fock.sq (wedge y x) := by
  have hF' : 0 < Fock.sq (wedge x y) := by rwa [h.swapped_sq]
  exact ⟨h.swap.rotate (by omega) hF', by rw [h.swap.third_sq (r := r) (by omega), h.swapped_sq]⟩

include hp

/-- Overlaps read from the polynomial of (y,y,holes x). -/
theorem first_readings (hq : p ≤ q) {k : ℕ} (hk : k < p+1) :
    let F := Fock.sq (wedge y x)
    let P := orbit y y (holes x)
    Ladder.traceMoment p k y y = pairing p (p+r) P (readSelf k) ∧
    F * Ladder.traceMoment p k y y = pairing p (p+r) P (holeSelfMerged k) ∧
    Ladder.traceMoment p k y x = pairing p (p+r) P (holeMixed p k) ∧
    F * Ladder.traceMoment p k y x = pairing p (p+r) P (holeMixedMerged p k) ∧
    F * Ladder.traceMoment p k y (third x y) = pairing p (p+r) P (holeCorner k) := by
  have dv : Degree (p+r) (holes x) := holes_degree (by omega) h.dy
  have nv : Fock.sq (holes x) = 1 := (holes_sq x).trans h.ny
  have s : Shape p (p+r) (q-p) (orbit y y (holes x)) _ _ := orbit_shape h.dx dv h.nx nv (by omega)
  have back (A : Mat ℂ) (hA : A 2 2 = 1) :
      evaluate (pivot A) (orbit y y (holes x)) = evaluate A (orbit y y x) :=
    pivot_twice h.dy (q := p+r) (by omega) y A hA
  have hF' : 0 < Fock.sq (wedge x y) := by rwa [h.swapped_sq]
  have dz := (companion h hd hF).1.dy
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact read_curve s (fun t ht z => power_self ht z)
      (curve_self h.dx nv (r := q+r) (by omega)) hk
  · exact read_curve s (M := fun z => pivot (mm (probe z) link))
      (fun t ht z => power_hole_self_merged hp ht z)
      (fun t => (back _ (merged_last t)).trans (curve_self_merged h (r := q+r) (by omega) t)) hk
  · exact read_curve s (M := fun z => pivot (outerProbe z)) (fun t ht z => power_hole_mixed ht z)
      (fun t => (back _ (by simp [outerProbe])).trans
        (curve_mixed h.dx h.nx h.dy (r := p+r) (by omega) t)) hk
  · exact read_curve s (M := fun z => pivot (rotate (mm (probe z) link)))
      (fun t ht z => power_hole_mixed_merged hp ht z)
      (fun t => (back _ (rotated_last t)).trans (curve_mixed_merged h (r := p+r) (by omega) t)) hk
  · refine read_curve s (M := fun z => pivot (corner z)) (c := fun k => Fock.sq (wedge y x) *
      Ladder.traceMoment p k y (third x y)) (fun t ht z => power_hole_corner hp ht z) (fun t => ?_) hk
    rw [back _ (by simp [corner]), corner_first h.dy h.dx h.nx (r := r) (by omega) hF',
      curve_mixed h.dx h.nx dz (r := p+q) (by omega), scaled_sum, h.swapped_sq]

omit hp in
/-- Overlaps read from the polynomial of the companion pair. -/
theorem second_readings {k : ℕ} (hk : k < p+1) :
    let F := Fock.sq (wedge y x)
    let P := orbit y y (third x y)
    Ladder.traceMoment p k y y = pairing p r P (readSelf k) ∧
    F * Ladder.traceMoment p k y y = pairing p r P (readSelfMerged k) ∧
    Ladder.traceMoment p k y (third x y) = pairing p r P (readMixed k) ∧
    F * Ladder.traceMoment p k y (third x y) = pairing p r P (readMixedMerged k) ∧
    F * Ladder.traceMoment p k y x = pairing p r P (readCorner p k) := by
  obtain ⟨g,eF⟩ := companion h hd hF
  have s : Shape p r q (orbit y y (third x y)) _ _ := orbit_shape g.dx g.dy g.nx g.ny (by omega)
  rw [← eF]
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact read_curve s (fun t ht z => power_self ht z)
      (curve_self h.dx g.ny (r := q+r) (by omega)) hk
  · exact read_curve s (fun t ht z => power_self_merged ht z)
      (curve_self_merged g (r := q+r) (by omega)) hk
  · exact read_curve s (fun t ht z => power_mixed ht z)
      (curve_mixed h.dx h.nx g.dy (r := p+q) (by omega)) hk
  · exact read_curve s (fun t ht z => power_mixed_merged ht z)
      (curve_mixed_merged g (r := p+q) (by omega)) hk
  · refine read_curve s (c := fun k => Fock.sq (wedge y (third x y)) *
      Ladder.traceMoment p k y x) (fun t ht z => power_corner ht z) (fun t => ?_) hk
    rw [h.swap.corner_second (r := r) (by omega), curve_mixed h.dx h.nx h.dy (r := p+r) (by omega),
      scaled_sum, eF, h.swapped_sq]

end
end B26.Color
