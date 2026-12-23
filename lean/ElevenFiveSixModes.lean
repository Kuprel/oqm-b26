import Overlaps

/-!
# Nonnegative modes

Each mode is the weight of one value of the total spin, written as a
rational combination of the overlaps.
-/

namespace B26.Color.ElevenFiveSix
open Finset B26.Fock Ladder
noncomputable section

variable {ι : Type} [LinearOrder ι] [Fintype ι] {x y z : State ι}

theorem mode_a01 (hy : Degree 5 y) (hx : Degree 11 x) (hd : Fintype.card ι = 22) :
    0 ≤ (1/8) * traceMoment 5 1 y x + (-1/20) * traceMoment 5 2 y x + (9/440) * traceMoment 5 3 y x + (-1/110) * traceMoment 5 4 y x + (5/1144) * traceMoment 5 5 y x := by
  obtain ⟨Q,hQ,-,mom,-⟩ := spectral (r := 6) hy hx (by norm_num) (by omega)
  have e0 := mom 0 (by norm_num)
  have e1 := mom 1 (by norm_num)
  have e2 := mom 2 (by norm_num)
  have e3 := mom 3 (by norm_num)
  have e4 := mom 4 (by norm_num)
  have e5 := mom 5 (by norm_num)
  simp only [sum_range_succ, range_zero, sum_empty, pairCoeff] at e0 e1 e2 e3 e4 e5
  refine (hQ 1).trans_eq ?_
  linear_combination (norm := skip) (-1/8) * e1 + (1/20) * e2 + (-9/440) * e3 + (1/110) * e4 + (-5/1144) * e5
  norm_num [Nat.choose]
  try ring

theorem mode_a14 (hy : Degree 5 y) (hx : Degree 11 x) (hd : Fintype.card ι = 22) :
    0 ≤ (5/1456) * traceMoment 5 0 y x + (-3/1232) * traceMoment 5 1 y x + (23/16016) * traceMoment 5 2 y x + (-1/2288) * traceMoment 5 3 y x + (-9/16016) * traceMoment 5 4 y x + (25/16016) * traceMoment 5 5 y x := by
  obtain ⟨Q,hQ,-,mom,-⟩ := spectral (r := 6) hy (holes_degree (q := 11) (by omega) hx) (by norm_num) (by omega)
  have e0 := mom 0 (by norm_num)
  rw [trace_holes hy hx (r := 11) (by omega) (by norm_num)] at e0
  have e1 := mom 1 (by norm_num)
  rw [trace_holes hy hx (r := 11) (by omega) (by norm_num)] at e1
  have e2 := mom 2 (by norm_num)
  rw [trace_holes hy hx (r := 11) (by omega) (by norm_num)] at e2
  have e3 := mom 3 (by norm_num)
  rw [trace_holes hy hx (r := 11) (by omega) (by norm_num)] at e3
  have e4 := mom 4 (by norm_num)
  rw [trace_holes hy hx (r := 11) (by omega) (by norm_num)] at e4
  have e5 := mom 5 (by norm_num)
  rw [trace_holes hy hx (r := 11) (by omega) (by norm_num)] at e5
  simp only [sum_range_succ, range_zero, sum_empty, pairCoeff] at e0 e1 e2 e3 e4 e5
  refine (hQ 4).trans_eq ?_
  linear_combination (norm := skip) (-1/1001) * e4 + (25/16016) * e5
  norm_num [Nat.choose]
  try ring

theorem mode_h02 (hy : Degree 5 y) (hd : Fintype.card ι = 22) :
    0 ≤ (1/120) * traceMoment 5 2 y y + (-1/240) * traceMoment 5 3 y y + (1/570) * traceMoment 5 4 y y + (-1/1368) * traceMoment 5 5 y y := by
  obtain ⟨Q,hQ,-,mom,-⟩ := spectral (r := 12) hy hy (by norm_num) (by omega)
  have e0 := mom 0 (by norm_num)
  have e1 := mom 1 (by norm_num)
  have e2 := mom 2 (by norm_num)
  have e3 := mom 3 (by norm_num)
  have e4 := mom 4 (by norm_num)
  have e5 := mom 5 (by norm_num)
  simp only [sum_range_succ, range_zero, sum_empty, pairCoeff] at e0 e1 e2 e3 e4 e5
  refine (hQ 2).trans_eq ?_
  linear_combination (norm := skip) (-1/120) * e2 + (1/240) * e3 + (-1/570) * e4 + (1/1368) * e5
  norm_num [Nat.choose]
  try ring

theorem mode_b03 (hy : Degree 5 y) (hz : Degree 6 z) (hd : Fintype.card ι = 22) :
    0 ≤ (1/680) * traceMoment 5 3 y z + (-2/1615) * traceMoment 5 4 y z + (1/1292) * traceMoment 5 5 y z := by
  obtain ⟨Q,hQ,-,mom,-⟩ := spectral (r := 11) hy hz (by norm_num) (by omega)
  have e0 := mom 0 (by norm_num)
  have e1 := mom 1 (by norm_num)
  have e2 := mom 2 (by norm_num)
  have e3 := mom 3 (by norm_num)
  have e4 := mom 4 (by norm_num)
  have e5 := mom 5 (by norm_num)
  simp only [sum_range_succ, range_zero, sum_empty, pairCoeff] at e0 e1 e2 e3 e4 e5
  refine (hQ 3).trans_eq ?_
  linear_combination (norm := skip) (-1/680) * e3 + (2/1615) * e4 + (-1/1292) * e5
  norm_num [Nat.choose]
  try ring

theorem mode_b04 (hy : Degree 5 y) (hz : Degree 6 z) (hd : Fintype.card ι = 22) :
    0 ≤ (1/3876) * traceMoment 5 4 y z + (-25/81396) * traceMoment 5 5 y z := by
  obtain ⟨Q,hQ,-,mom,-⟩ := spectral (r := 11) hy hz (by norm_num) (by omega)
  have e0 := mom 0 (by norm_num)
  have e1 := mom 1 (by norm_num)
  have e2 := mom 2 (by norm_num)
  have e3 := mom 3 (by norm_num)
  have e4 := mom 4 (by norm_num)
  have e5 := mom 5 (by norm_num)
  simp only [sum_range_succ, range_zero, sum_empty, pairCoeff] at e0 e1 e2 e3 e4 e5
  refine (hQ 4).trans_eq ?_
  linear_combination (norm := skip) (-1/3876) * e4 + (25/81396) * e5
  norm_num [Nat.choose]
  try ring

theorem mode_b13 (hy : Degree 5 y) (hz : Degree 6 z) (hd : Fintype.card ι = 22) :
    0 ≤ (2/21) * traceMoment 5 0 y z + (-2/63) * traceMoment 5 1 y z + (-1/315) * traceMoment 5 2 y z + (1/105) * traceMoment 5 3 y z + (4/315) * traceMoment 5 4 y z + (-4/63) * traceMoment 5 5 y z := by
  obtain ⟨Q,hQ,-,mom,-⟩ := spectral (r := 1) hy (holes_degree (q := 16) (by omega) hz) (by norm_num) (by omega)
  have e0 := mom 0 (by norm_num)
  rw [trace_holes hy hz (r := 16) (by omega) (by norm_num)] at e0
  have e1 := mom 1 (by norm_num)
  rw [trace_holes hy hz (r := 16) (by omega) (by norm_num)] at e1
  have e2 := mom 2 (by norm_num)
  rw [trace_holes hy hz (r := 16) (by omega) (by norm_num)] at e2
  have e3 := mom 3 (by norm_num)
  rw [trace_holes hy hz (r := 16) (by omega) (by norm_num)] at e3
  have e4 := mom 4 (by norm_num)
  rw [trace_holes hy hz (r := 16) (by omega) (by norm_num)] at e4
  have e5 := mom 5 (by norm_num)
  rw [trace_holes hy hz (r := 16) (by omega) (by norm_num)] at e5
  simp only [sum_range_succ, range_zero, sum_empty, pairCoeff] at e0 e1 e2 e3 e4 e5
  refine (hQ 3).trans_eq ?_
  linear_combination (norm := skip) (-1/35) * e3 + (16/315) * e4 + (-4/63) * e5
  norm_num [Nat.choose]
  try ring

end
end B26.Color.ElevenFiveSix
