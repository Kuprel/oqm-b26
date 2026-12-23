import TwelveCheckS1A
import TwelveCheckS1B
import TwelveCheckS1C
import TwelveCheckS1D
import TwelveValidS1

/-!
# Twelve particles, joining the groups of rows after the other complement

The groups contain every row once and their sums add up.
-/

namespace B26.Color.AllSizes.Twelve

set_option maxHeartbeats 80000000
set_option maxRecDepth 65536

theorem s1Cover : (s1Parts.map Prod.fst).flatten = List.range s1TestA.tabs.length := by
  decide +kernel

theorem s1Merged : agrees (sumWith (·+·) 0 s1Parts fun p => p.2.encode) s1Array.encode = true := by
  decide +kernel

theorem s1Checked : ∀ p ∈ s1Parts, inGrid 7 11 (p.2.map Prod.fst) = true ∧
    agrees (sumWith (·+·) 0 p.1 (Test.row (growPair (-1)) s1TestA)) p.2.encode = true := by
  simp only [s1Parts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true]
  exact ⟨s1CheckedA,s1CheckedB,s1CheckedC,s1CheckedD⟩

end B26.Color.AllSizes.Twelve
