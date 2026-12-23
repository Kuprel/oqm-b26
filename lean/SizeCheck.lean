import SizeCheckP1
import SizeCheckP2
import SizeCheckQ
import SizeCheckS1
import SizeCheckS2
import SizeMoveQ
import SizeMoveS1
import SizeMoveS2
import SizeRelations

/-!
# The five-against-five bound for every even number of holes

The nonnegative sums and the symmetry relations add up to a nonnegative
combination of the equations for a maximizing pair. The number of holes
is 2n+6. Fewer holes were handled before.
-/

namespace B26.Color
open B26.Fock
namespace AllSizes

set_option maxHeartbeats 80000000
set_option maxRecDepth 65536

/-- Numerator and denominator of the target ratio at 2n+6 holes. -/
def ratioU : Coef := [120,54,6]
def ratioV : Coef := [42,13,1]

def sums : List Combination := [p1Array,p2Array,qMoved,s1Moved,s2Moved]

theorem zeroGrid : inGrid 5 5 (zeroes.map Prod.fst) = true := by decide +kernel

theorem weightsValid : multipliers weights = true := by decide +kernel

theorem totalChecked : agrees (total sums + relations zeroes) (gapCode 5 ratioU ratioV weights) = true := by
  decide +kernel

end AllSizes

open AllSizes

theorem sharp_five_five (n : ℕ) : Sharp 5 5 (2*n+6) := by
  intro P Q S F h
  have size : 5+(2*n+6) = 11+2*n := by omega
  have tq := h.toShape.transferQ (by decide)
  have ts := h.toShape.transferS (by decide) (by decide)
  have bq := h.weightQ
  have bs := h.weightS
  rw [size] at tq ts bq bs
  have hf : 5 ≤ 7 := by decide
  have he : ((11:ℕ):ℤ) = 5+(5:ℕ)+1 := by norm_num
  have b := value_le (l := sums) (n := n) h ?_ zeroGrid weightsValid totalChecked
  · rw [show 5/2 = 2 by decide, show (2*n+6)/2 = n+3 by omega, yang_pair,
      le_div_iff₀ (by positivity)]
    simp only [ratioU, ratioV, Coef.at_cons, Coef.at_nil] at b
    push_cast at b ⊢
    nlinarith [b]
  simp only [sums, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨p1Grid,fixed_nonneg h.pos h.weight h.realP p1Valid p1Grid p1Checked⟩,
    ⟨p2Grid,fixed_nonneg h.pos h.weight h.realP p2Valid p2Grid p2Checked⟩,
    ⟨qMovedGrid,moved_nonneg tq qGrid qMovedGrid
      (grow_nonneg hf he h.posQ bq h.realQ qValid qGrid qChecked) qMovedChecked⟩,
    ⟨s1MovedGrid,moved_nonneg ts s1Grid s1MovedGrid
      (grow_nonneg hf he h.posS bs h.realS s1Valid s1Grid s1Checked) s1MovedChecked⟩,
    ⟨s2MovedGrid,moved_nonneg ts s2Grid s2MovedGrid
      (grow_nonneg hf he h.posS bs h.realS s2Valid s2Grid s2Checked) s2MovedChecked⟩⟩

end B26.Color
