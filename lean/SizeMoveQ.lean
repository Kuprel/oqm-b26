import SizeGap
import SizeTestsQ

/-!
# Undoing one complement

One comparison of integers proves the identity for all sizes.
-/

namespace B26.Color.AllSizes

set_option maxHeartbeats 80000000
set_option maxRecDepth 65536

theorem qGrid : inGrid 5 11 (qArray.map Prod.fst) = true := by decide +kernel

theorem qMovedGrid : inGrid 5 5 (qMoved.map Prod.fst) = true := by decide +kernel

theorem qMovedChecked : agrees (moved 5 id qArray) qMoved.encode = true := by decide +kernel

end B26.Color.AllSizes
