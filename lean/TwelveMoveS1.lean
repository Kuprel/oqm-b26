import SizeGap
import TwelveTestsS1

/-!
# Twelve particles, undoing the other complement

One comparison of integers proves the identity for all sizes.
-/

namespace B26.Color.AllSizes.Twelve

set_option maxHeartbeats 80000000
set_option maxRecDepth 65536

theorem s1Grid : inGrid 7 11 (s1Array.map Prod.fst) = true := by decide +kernel

theorem s1MovedGrid : inGrid 5 7 (s1Moved.map Prod.fst) = true := by decide +kernel

theorem s1MovedChecked : agrees (moved 7 Tab.rot s1Array) s1Moved.encode = true := by decide +kernel

end B26.Color.AllSizes.Twelve
