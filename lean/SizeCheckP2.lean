import SizeGap
import SizeTestsP2

/-!
# Checking tests on the original coefficients

One comparison of integers proves the identity for all sizes.
-/

namespace B26.Color.AllSizes

set_option maxHeartbeats 80000000
set_option maxRecDepth 65536

theorem p2Valid : fixedTests 5 p2Tests = true := by decide +kernel

theorem p2Grid : inGrid 5 5 (p2Array.map Prod.fst) = true := by decide +kernel

theorem p2Checked : agrees (sumWith (·+·) 0 p2Tests (Test.encode fixedPair)) p2Array.encode = true := by
  decide +kernel

end B26.Color.AllSizes
