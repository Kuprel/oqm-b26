import SizeGap
import SizeTestsS2

/-!
# Undoing the other complement

One comparison of integers proves the identity for all sizes.
-/

namespace B26.Color.AllSizes

set_option maxHeartbeats 80000000
set_option maxRecDepth 65536

theorem s2Grid : inGrid 5 11 (s2Array.map Prod.fst) = true := by decide +kernel

theorem s2MovedGrid : inGrid 5 5 (s2Moved.map Prod.fst) = true := by decide +kernel

theorem s2MovedChecked : agrees (moved 5 Tab.rot s2Array) s2Moved.encode = true := by decide +kernel

end B26.Color.AllSizes
