import SizeGap
import SizeTestsQ

/-!
# Checking tests after one complement

One comparison of integers proves the identity for all sizes.
-/

namespace B26.Color.AllSizes

set_option maxHeartbeats 80000000
set_option maxRecDepth 65536

theorem qValid : growTests 5 11 qTests = true := by decide +kernel

theorem qChecked : agrees (sumWith (·+·) 0 qTests (Test.encode (growPair 1))) qArray.encode = true := by
  decide +kernel

end B26.Color.AllSizes
