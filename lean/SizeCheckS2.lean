import SizeGap
import SizeTestsS2

/-!
# Checking tests after the other complement

One comparison of integers proves the identity for all sizes.
-/

namespace B26.Color.AllSizes

set_option maxHeartbeats 80000000
set_option maxRecDepth 65536

theorem s2Valid : growTests 5 11 s2Tests = true := by decide +kernel

theorem s2Checked : agrees (sumWith (·+·) 0 s2Tests (Test.encode (growPair 1))) s2Array.encode = true := by
  decide +kernel

end B26.Color.AllSizes
