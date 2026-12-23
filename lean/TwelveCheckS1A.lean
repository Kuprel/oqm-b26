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

theorem s1CheckedA : inGrid 7 11 (s1PartA.map Prod.fst) = true ∧
    agrees (sumWith (·+·) 0 s1RowsA (Test.row (growPair (-1)) s1TestA)) s1PartA.encode = true := by
  constructor <;> decide +kernel

end B26.Color.AllSizes.Twelve
