import SizeGap
import SizeTestsP1

/-!
# Checking tests on the original coefficients

One comparison of integers proves the identity for all sizes.
-/

namespace B26.Color.AllSizes

set_option maxHeartbeats 80000000
set_option maxRecDepth 65536

theorem p1Valid : fixedTests 5 p1Tests = true := by decide +kernel

theorem p1Grid : inGrid 5 5 (p1Array.map Prod.fst) = true := by decide +kernel

theorem p1Checked : agrees (sumWith (·+·) 0 p1Tests (Test.encode fixedPair)) p1Array.encode = true := by
  decide +kernel

end B26.Color.AllSizes
