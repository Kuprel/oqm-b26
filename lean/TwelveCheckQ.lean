import SizeGap
import TwelveTestsQ

/-!
# Twelve particles, checking tests after one complement

One comparison of integers proves the identity for all sizes.
-/

namespace B26.Color.AllSizes.Twelve

set_option maxHeartbeats 80000000
set_option maxRecDepth 65536

theorem qValid : growTests 5 9 qTests = true := by decide +kernel

theorem qChecked : agrees (sumWith (·+·) 0 qTests (Test.encode (growPair (-1)))) qArray.encode = true := by
  decide +kernel

end B26.Color.AllSizes.Twelve
