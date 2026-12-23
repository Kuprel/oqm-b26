import SizeGap
import TwelveTestsS2

/-!
# Twelve particles, undoing the other complement

One comparison of integers proves the identity for all sizes.
-/

namespace B26.Color.AllSizes.Twelve

set_option maxHeartbeats 80000000
set_option maxRecDepth 65536

theorem s2Grid : inGrid 7 11 (s2Array.map Prod.fst) = true := by decide +kernel

theorem s2MovedGrid : inGrid 5 7 (s2Moved.map Prod.fst) = true := by decide +kernel

theorem s2MovedChecked : agrees (moved 7 Tab.rot s2Array) s2Moved.encode = true := by decide +kernel

end B26.Color.AllSizes.Twelve
