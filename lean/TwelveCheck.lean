import TwelveCheckP
import TwelveCheckQ
import TwelveMoveQ
import TwelveCheckS1
import TwelveMoveS1
import TwelveCheckS2
import TwelveMoveS2
import TwelveRelations

/-!
# The five-against-seven bound for every even number of holes from four on

The nonnegative sums and the symmetry relations add up to a nonnegative
combination of the equations for a maximizing pair. The number of holes
is 2n+4. Fewer holes follow from complementation.
-/

namespace B26.Color
open B26.Fock
namespace AllSizes.Twelve

set_option maxHeartbeats 80000000
set_option maxRecDepth 65536

def sums : List Combination := [pArray,qMoved,s1Moved,s2Moved]

theorem zeroGrid : inGrid 5 7 (zeroes.map Prod.fst) = true := by decide +kernel

theorem weightsValid : multipliers weights = true := by decide +kernel

theorem totalChecked : agrees (total sums + relations zeroes)
    (gapCode 7 ratioU ratioV weights) = true := by
  decide +kernel

end AllSizes.Twelve

open AllSizes AllSizes.Twelve

theorem sharp_five_seven (n : ℕ) : Sharp 5 7 (2*n+4) := by
  intro P Q S F h
  have sq : 5+(2*n+4) = 9+2*n := by omega
  have ss : 7+(2*n+4) = 11+2*n := by omega
  have tq := h.toShape.transferQ (by decide)
  have ts := h.toShape.transferS (by decide) (by decide)
  have bq := h.weightQ
  have bs := h.weightS
  rw [sq] at tq bq
  rw [ss] at ts bs
  have eq : ((9:ℕ):ℤ) = 5+(5:ℕ)+(-1) := by norm_num
  have es : ((11:ℕ):ℤ) = 5+(7:ℕ)+(-1) := by norm_num
  have b := value_le (l := Twelve.sums) (n := n) h ?_ Twelve.zeroGrid Twelve.weightsValid
    Twelve.totalChecked
  · have sym : yang (5/2) (7/2) ((2*n+4)/2) = yang 3 2 (n+2) := by
      rw [show 5/2 = 2 by decide, show 7/2 = 3 by decide, show (2*n+4)/2 = n+2 by omega,
        yang_swap]
    rw [sym, yang_pair, le_div_iff₀ (by positivity)]
    simp only [ratioU, ratioV, Coef.at_cons, Coef.at_nil] at b
    push_cast at b ⊢
    nlinarith [b]
  simp only [Twelve.sums, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true]
  exact ⟨⟨pGrid,fixed_nonneg h.pos h.weight h.realP pValid pGrid pChecked⟩,
    ⟨qMovedGrid,moved_nonneg tq qGrid qMovedGrid
      (grow_nonneg (by decide) eq h.posQ bq h.realQ qValid qGrid qChecked) qMovedChecked⟩,
    ⟨s1MovedGrid,moved_nonneg ts s1Grid s1MovedGrid
      (parts_nonneg (by decide) es h.posS bs h.realS s1Valid s1Cover s1Checked s1Grid
        s1Merged) s1MovedChecked⟩,
    ⟨s2MovedGrid,moved_nonneg ts s2Grid s2MovedGrid
      (grow_nonneg (by decide) es h.posS bs h.realS s2Valid s2Grid s2Checked) s2MovedChecked⟩⟩

end B26.Color
