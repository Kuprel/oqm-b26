import SizeGap
import SizeTestsS1

/-!
# Checking tests after the other complement

One comparison of integers proves the identity for all sizes.
-/

namespace B26.Color.AllSizes

set_option maxHeartbeats 80000000
set_option maxRecDepth 65536

theorem s1Valid : growTests 5 11 s1Tests = true := by decide +kernel

theorem s1Checked : agrees (sumWith (·+·) 0 s1Tests (Test.encode (growPair 1))) s1Array.encode = true := by
  decide +kernel

end B26.Color.AllSizes
