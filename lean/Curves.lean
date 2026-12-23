import Readings

/-!
# Tables along the curves

The value of a table on each curve, expanded in powers of the parameter.
-/

namespace B26.Color
open Finset
noncomputable section

variable {p q : ℕ} {t : Tab}

lemma signed (z : ℂ) (m : ℕ) : (((-1)^m : ℤ) : ℂ) * z^m = (-z)^m := by
  rw [neg_pow z]; push_cast; rfl

lemma signed' (z : ℂ) (m : ℕ) : ((-(-1)^m : ℤ) : ℂ) * z^m = -(-z)^m := by
  rw [neg_pow z]; push_cast; ring

lemma power_self (h : t ∈ grid p p q) (z : ℂ) :
    t.power (probe z) = ∑ k ∈ range (p+1), (readSelf k t : ℂ) * z^k := by
  obtain ⟨-,h2,-⟩ := grid_sums h
  have e := sum_single (n := p+1) (show t.v.a < p+1 by omega)
    (t.u.c = 0 ∧ t.v.c = 0 ∧ t.w.a = 0 ∧ t.w.b = 0) (fun k => (-1)^k) z
  simp only [and_assoc] at e
  simp only [readSelf]
  rw [e, signed]
  simp [Tab.power, probe, rotate, mm, adj, pivot, s23, eye, shear, zero_pow_eq]
  split_ifs <;> simp_all

lemma power_self_merged (h : t ∈ grid p p q) (z : ℂ) :
    t.power (mm (probe z) link) = ∑ k ∈ range (p+1), (readSelfMerged k t : ℂ) * z^k := by
  obtain ⟨-,h2,-⟩ := grid_sums h
  simp only [readSelfMerged]
  rw [sum_single (show t.v.a < p+1 by omega) (t.w.a = 0) (fun k => (-1)^k) z, signed]
  simp [Tab.power, probe, rotate, mm, adj, pivot, s23, eye, shear, link, zero_pow_eq]

lemma power_mixed (h : t ∈ grid p p q) (z : ℂ) :
    t.power (outerProbe z) = ∑ k ∈ range (p+1), (readMixed k t : ℂ) * z^k := by
  obtain ⟨-,-,-,h4,-⟩ := grid_sums h
  have e := sum_single (n := p+1) (show t.w.a < p+1 by omega)
    (t.u.b = 0 ∧ t.v.a = 0 ∧ t.v.c = 0 ∧ t.w.b = 0) (fun k => (-1)^k) z
  simp only [and_assoc] at e
  simp only [readMixed]
  rw [e, signed]
  simp [Tab.power, outerProbe, zero_pow_eq]
  split_ifs <;> simp_all

lemma power_mixed_merged (h : t ∈ grid p p q) (z : ℂ) :
    t.power (rotate (mm (probe z) link)) = ∑ k ∈ range (p+1), (readMixedMerged k t : ℂ) * z^k := by
  obtain ⟨-,-,-,h4,-⟩ := grid_sums h
  simp only [readMixedMerged]
  rw [sum_single (show t.w.a < p+1 by omega) (t.v.a = 0) (fun k => (-1)^k) z, signed]
  simp [Tab.power, probe, rotate, mm, adj, pivot, s23, eye, shear, link, zero_pow_eq]

lemma power_corner (h : t ∈ grid p p q) (z : ℂ) :
    t.power (corner z) = ∑ k ∈ range (p+1), (readCorner p k t : ℂ) * z^k := by
  obtain ⟨-,-,-,h4,-⟩ := grid_sums h
  simp only [readCorner, Int.cast_natCast]
  rw [sum_binomial (n := t.v.a+t.w.a) (by omega)]
  simp [Tab.power, corner, pow_add, mul_assoc]

lemma power_hole_self_merged (hp : Odd p) (h : t ∈ grid p p q) (z : ℂ) :
    t.power (pivot (mm (probe z) link)) = ∑ k ∈ range (p+1), (holeSelfMerged k t : ℂ) * z^k := by
  obtain ⟨-,h2,-,-,h5,-⟩ := grid_sums h
  have e := sum_single (n := p+1) (show t.v.a < p+1 by omega)
    (t.u.b = 0 ∧ t.v.b = 0 ∧ t.w.a = 0) (fun k => -(-1)^k) z
  simp only [and_assoc] at e
  simp only [holeSelfMerged]
  rw [e, signed']
  simp [Tab.power, probe, rotate, mm, adj, pivot, s23, eye, shear, link, zero_pow_eq]
  split_ifs <;> simp_all

lemma power_hole_mixed (h : t ∈ grid p p q) (z : ℂ) :
    t.power (pivot (outerProbe z)) = ∑ k ∈ range (p+1), (holeMixed p k t : ℂ) * z^k := by
  obtain ⟨-,h2,-,h4,-⟩ := grid_sums h
  by_cases c : t.u.b = 0 ∧ t.v.a = 0 ∧ t.v.c = 0 ∧ t.w.b = 0
  · simp only [holeMixed, if_pos c, Int.cast_natCast]
    rw [sum_binomial (n := t.w.a) (by omega)]
    simp [Tab.power, outerProbe, pivot, c]
  · simp only [holeMixed, if_neg c, Int.cast_zero, zero_mul, sum_const_zero]
    simp [Tab.power, outerProbe, pivot, zero_pow_eq]
    tauto

lemma power_hole_mixed_merged (hp : Odd p) (h : t ∈ grid p p q) (z : ℂ) :
    t.power (pivot (rotate (mm (probe z) link))) =
      ∑ k ∈ range (p+1), (holeMixedMerged p k t : ℂ) * z^k := by
  obtain ⟨-,-,-,h4,h5,-⟩ := grid_sums h
  by_cases c : t.u.b = 0 ∧ t.v.b = 0
  · have w : t.w.b = p := by omega
    simp only [holeMixedMerged, if_pos c, Int.cast_neg, Int.cast_natCast, neg_mul, sum_neg_distrib]
    rw [sum_binomial (n := t.v.a+t.w.a) (by omega)]
    simp [Tab.power, probe, rotate, mm, adj, pivot, s23, eye, shear, link, c, w, pow_add, hp.neg_one_pow]
    ring
  · simp only [holeMixedMerged, if_neg c, Int.cast_zero, zero_mul, sum_const_zero]
    simp [Tab.power, probe, rotate, mm, adj, pivot, s23, eye, shear, link, zero_pow_eq]
    tauto

lemma power_hole_corner (hp : Odd p) (h : t ∈ grid p p q) (z : ℂ) :
    t.power (pivot (corner z)) = ∑ k ∈ range (p+1), (holeCorner k t : ℂ) * z^k := by
  obtain ⟨-,-,-,h4,h5,-⟩ := grid_sums h
  have e := sum_single (n := p+1) (show t.w.a < p+1 by omega)
    (t.u.b = 0 ∧ t.v.a = 0 ∧ t.v.b = 0) (fun k => -(-1)^k) z
  simp only [and_assoc] at e
  simp only [holeCorner]
  rw [e, signed']
  simp [Tab.power, corner, pivot, zero_pow_eq]
  split_ifs <;> simp_all

end
end B26.Color
