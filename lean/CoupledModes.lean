import Overlaps

/-!
# Nonnegative modes

Each mode is the weight of one value of the total spin, written as a
rational combination of the overlaps.
-/

namespace B26.Color.Coupled
open Finset B26.Fock Ladder
noncomputable section

variable {ι : Type} [LinearOrder ι] [Fintype ι] {x y z : State ι}

theorem mode_a01 (hy : Degree 5 y) (hx : Degree 13 x) (hd : Fintype.card ι = 22) :
    0 ≤ (1/6) * traceMoment 5 1 y x + (-1/12) * traceMoment 5 2 y x + (1/24) * traceMoment 5 3 y x + (-1/45) * traceMoment 5 4 y x + (5/396) * traceMoment 5 5 y x := by
  obtain ⟨Q,hQ,-,mom,-⟩ := spectral (r := 4) hy hx (by norm_num) (by omega)
  have e0 := mom 0 (by norm_num)
  have e1 := mom 1 (by norm_num)
  have e2 := mom 2 (by norm_num)
  have e3 := mom 3 (by norm_num)
  have e4 := mom 4 (by norm_num)
  have e5 := mom 5 (by norm_num)
  simp only [sum_range_succ, range_zero, sum_empty, pairCoeff] at e0 e1 e2 e3 e4 e5
  refine (hQ 1).trans_eq ?_
  linear_combination (norm := skip) (-1/6) * e1 + (1/12) * e2 + (-1/24) * e3 + (1/45) * e4 + (-5/396) * e5
  norm_num [Nat.choose]
  try ring

theorem mode_a03 (hy : Degree 5 y) (hx : Degree 13 x) (hd : Fintype.card ι = 22) :
    0 ≤ (1/120) * traceMoment 5 3 y x + (-1/90) * traceMoment 5 4 y x + (5/468) * traceMoment 5 5 y x := by
  obtain ⟨Q,hQ,-,mom,-⟩ := spectral (r := 4) hy hx (by norm_num) (by omega)
  have e0 := mom 0 (by norm_num)
  have e1 := mom 1 (by norm_num)
  have e2 := mom 2 (by norm_num)
  have e3 := mom 3 (by norm_num)
  have e4 := mom 4 (by norm_num)
  have e5 := mom 5 (by norm_num)
  simp only [sum_range_succ, range_zero, sum_empty, pairCoeff] at e0 e1 e2 e3 e4 e5
  refine (hQ 3).trans_eq ?_
  linear_combination (norm := skip) (-1/120) * e3 + (1/90) * e4 + (-5/468) * e5
  norm_num [Nat.choose]
  try ring

theorem mode_a14 (hy : Degree 5 y) (hx : Degree 13 x) (hd : Fintype.card ι = 22) :
    0 ≤ (1/504) * traceMoment 5 0 y x + (-47/32760) * traceMoment 5 1 y x + (29/32760) * traceMoment 5 2 y x + (-11/32760) * traceMoment 5 3 y x + (-1/4680) * traceMoment 5 4 y x + (5/6552) * traceMoment 5 5 y x := by
  obtain ⟨Q,hQ,-,mom,-⟩ := spectral (r := 8) hy (holes_degree (q := 9) (by omega) hx) (by norm_num) (by omega)
  have e0 := mom 0 (by norm_num)
  rw [trace_holes hy hx (r := 9) (by omega) (by norm_num)] at e0
  have e1 := mom 1 (by norm_num)
  rw [trace_holes hy hx (r := 9) (by omega) (by norm_num)] at e1
  have e2 := mom 2 (by norm_num)
  rw [trace_holes hy hx (r := 9) (by omega) (by norm_num)] at e2
  have e3 := mom 3 (by norm_num)
  rw [trace_holes hy hx (r := 9) (by omega) (by norm_num)] at e3
  have e4 := mom 4 (by norm_num)
  rw [trace_holes hy hx (r := 9) (by omega) (by norm_num)] at e4
  have e5 := mom 5 (by norm_num)
  rw [trace_holes hy hx (r := 9) (by omega) (by norm_num)] at e5
  simp only [sum_range_succ, range_zero, sum_empty, pairCoeff] at e0 e1 e2 e3 e4 e5
  refine (hQ 4).trans_eq ?_
  linear_combination (norm := skip) (-1/1820) * e4 + (5/6552) * e5
  norm_num [Nat.choose]
  try ring

theorem mode_h03 (hy : Degree 5 y) (hd : Fintype.card ι = 22) :
    0 ≤ (1/816) * traceMoment 5 3 y y + (-1/1020) * traceMoment 5 4 y y + (5/8568) * traceMoment 5 5 y y := by
  obtain ⟨Q,hQ,-,mom,-⟩ := spectral (r := 12) hy hy (by norm_num) (by omega)
  have e0 := mom 0 (by norm_num)
  have e1 := mom 1 (by norm_num)
  have e2 := mom 2 (by norm_num)
  have e3 := mom 3 (by norm_num)
  have e4 := mom 4 (by norm_num)
  have e5 := mom 5 (by norm_num)
  simp only [sum_range_succ, range_zero, sum_empty, pairCoeff] at e0 e1 e2 e3 e4 e5
  refine (hQ 3).trans_eq ?_
  linear_combination (norm := skip) (-1/816) * e3 + (1/1020) * e4 + (-5/8568) * e5
  norm_num [Nat.choose]
  try ring

theorem mode_h14 (hy : Degree 5 y) (hd : Fintype.card ι = 22) :
    0 ≤ (1/28) * traceMoment 5 0 y y + (-3/140) * traceMoment 5 1 y y + (1/140) * traceMoment 5 2 y y + (1/140) * traceMoment 5 3 y y + (-3/140) * traceMoment 5 4 y y + (1/28) * traceMoment 5 5 y y := by
  obtain ⟨Q,hQ,-,mom,-⟩ := spectral (r := 0) hy (holes_degree (q := 17) (by omega) hy) (by norm_num) (by omega)
  have e0 := mom 0 (by norm_num)
  rw [trace_holes hy hy (r := 17) (by omega) (by norm_num)] at e0
  have e1 := mom 1 (by norm_num)
  rw [trace_holes hy hy (r := 17) (by omega) (by norm_num)] at e1
  have e2 := mom 2 (by norm_num)
  rw [trace_holes hy hy (r := 17) (by omega) (by norm_num)] at e2
  have e3 := mom 3 (by norm_num)
  rw [trace_holes hy hy (r := 17) (by omega) (by norm_num)] at e3
  have e4 := mom 4 (by norm_num)
  rw [trace_holes hy hy (r := 17) (by omega) (by norm_num)] at e4
  have e5 := mom 5 (by norm_num)
  rw [trace_holes hy hy (r := 17) (by omega) (by norm_num)] at e5
  simp only [sum_range_succ, range_zero, sum_empty, pairCoeff] at e0 e1 e2 e3 e4 e5
  refine (hQ 4).trans_eq ?_
  linear_combination (norm := skip) (-1/70) * e4 + (1/28) * e5
  norm_num [Nat.choose]
  try ring

theorem mode_b03 (hy : Degree 5 y) (hz : Degree 4 z) (hd : Fintype.card ι = 22) :
    0 ≤ (1/969) * traceMoment 4 3 z y + (-16/20349) * traceMoment 4 4 z y := by
  obtain ⟨Q,hQ,-,mom,-⟩ := spectral (r := 13) hz hy (by norm_num) (by omega)
  have e0 := mom 0 (by norm_num)
  have e1 := mom 1 (by norm_num)
  have e2 := mom 2 (by norm_num)
  have e3 := mom 3 (by norm_num)
  have e4 := mom 4 (by norm_num)
  simp only [sum_range_succ, range_zero, sum_empty, pairCoeff] at e0 e1 e2 e3 e4
  refine (hQ 3).trans_eq ?_
  linear_combination (norm := skip) (-1/969) * e3 + (16/20349) * e4
  norm_num [Nat.choose]
  try ring

end
end B26.Color.Coupled
