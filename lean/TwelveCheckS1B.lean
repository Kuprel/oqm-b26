import SizeGap
import TwelveTestsS1
import TwelvePartsS1

/-!
# Twelve particles, one group of rows after the other complement

One comparison of integers proves the identity for all sizes.
-/

namespace B26.Color.AllSizes.Twelve

set_option maxHeartbeats 80000000
set_option maxRecDepth 65536

theorem s1CheckedB : inGrid 7 11 (s1PartB.map Prod.fst) = true ∧
    agrees (sumWith (·+·) 0 s1RowsB (Test.row (growPair (-1)) s1TestA)) s1PartB.encode = true := by
  constructor <;> decide +kernel

end B26.Color.AllSizes.Twelve
