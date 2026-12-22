import B26.Scalar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Scalar comparisons for the three-form argument in THREE_SHARP.md. -/
namespace B26.Color.ThreeSharp
noncomputable section

def target (b c : ℝ) := (b+1)*(c+1)/(b+c+1)
def base (b c : ℝ) := b*(c+2)/(b+c+1)
def coef (b c : ℝ) := (b+1)*c^2/(b*(c+1)*(c+2))
def zbase (b c : ℝ) := 2*c/(b+c+1)
def limit (b c : ℝ) := zbase b c/((2*b+1)*coef b c)
def slope (b c : ℝ) := (5*c-3-3*(c+1)*coef b c)/(4*c+6)

variable {b c : ℝ}

set_option maxHeartbeats 4000000 in
theorem cap_big (hb : 3 ≤ b) (hc : 3 ≤ c) :
    limit b c * (3+slope b c*base b c) ≤ 5/16 * (limit b c+base b c) := by
  obtain ⟨j,hj,rfl⟩ := exists_nonneg_add_of_le hb
  obtain ⟨k,hk,rfl⟩ := exists_nonneg_add_of_le hc
  unfold limit zbase base slope coef
  rw [← sub_nonneg]
  field_simp
  ring_nf
  positivity

set_option maxHeartbeats 2000000 in
theorem cap_two (hb : 4 ≤ b) :
    limit b 2 * (4+((3-3*coef b 2)/5)*base b 2) ≤ 5/16 * (limit b 2+base b 2) := by
  obtain ⟨j,hj,rfl⟩ := exists_nonneg_add_of_le hb
  unfold limit zbase base coef
  rw [← sub_nonneg]
  field_simp
  ring_nf
  positivity

theorem coef_pos (hb : 0 < b) (hc : 0 < c) : 0 < coef b c := by
  unfold coef
  positivity

end
end B26.Color.ThreeSharp

namespace B26.Color.ThreeSharp
noncomputable section
variable {b c : ℝ}

set_option maxHeartbeats 1800000

lemma bound_large (hb : 3 ≤ b) (hc : 3 ≤ c) :
    (1/coef b c-1)*(zbase b c/(2*b+1)) ≤ 9/100 := by
  obtain ⟨j,hj,rfl⟩ := exists_nonneg_add_of_le hb
  obtain ⟨k,hk,rfl⟩ := exists_nonneg_add_of_le hc
  unfold coef zbase
  rw [← sub_nonneg]
  field_simp
  ring_nf
  positivity

lemma bound_large_two (hb : 4 ≤ b) :
    (1/coef b 2-1)*(zbase b 2/(2*b+1)) ≤ 9/100 := by
  obtain ⟨j,hj,rfl⟩ := exists_nonneg_add_of_le hb
  unfold coef zbase
  rw [← sub_nonneg]
  field_simp
  ring_nf
  positivity

lemma bound_small (hb : 3 ≤ b) (hc : 3 ≤ c) :
    (1/coef b c-1)*(zbase b c+target b c/(16*b)) ≤ 9/10 := by
  obtain ⟨j,hj,rfl⟩ := exists_nonneg_add_of_le hb
  obtain ⟨k,hk,rfl⟩ := exists_nonneg_add_of_le hc
  unfold coef zbase target
  rw [← sub_nonneg]
  field_simp
  ring_nf
  positivity

lemma bound_small_two (hb : 4 ≤ b) :
    (1/coef b 2-1)*(zbase b 2+target b 2/(16*b)) ≤ 9/10 := by
  obtain ⟨j,hj,rfl⟩ := exists_nonneg_add_of_le hb
  unfold coef zbase target
  rw [← sub_nonneg]
  field_simp
  ring_nf
  positivity

lemma bound_small_more (hb : 3 ≤ b) (hc : b+2 ≤ c) :
    (1/coef b c-1)*(2*zbase b c-1+target b c/(16*b)) ≤ 9/10 := by
  obtain ⟨j,hj,rfl⟩ := exists_nonneg_add_of_le hb
  obtain ⟨k,hk,rfl⟩ := exists_nonneg_add_of_le hc
  unfold coef zbase target
  rw [← sub_nonneg]
  field_simp
  ring_nf
  positivity

end
end B26.Color.ThreeSharp
