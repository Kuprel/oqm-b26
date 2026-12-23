import SizeGap
import TwelveTestsP

/-!
# Twelve particles, checking tests on the original coefficients

One comparison of integers proves the identity for all sizes.
-/

namespace B26.Color.AllSizes.Twelve

set_option maxHeartbeats 80000000
set_option maxRecDepth 65536

theorem pValid : fixedTests 7 pTests = true := by decide +kernel

theorem pGrid : inGrid 5 7 (pArray.map Prod.fst) = true := by decide +kernel

theorem pChecked : agrees (sumWith (·+·) 0 pTests (Test.encode fixedPair)) pArray.encode = true := by
  decide +kernel

end B26.Color.AllSizes.Twelve
