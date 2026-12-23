import CoupledXTestP2

/-!
# Positivity of the generated matrices
-/

namespace B26.Color.CoupledX

set_option maxRecDepth 65536
set_option maxHeartbeats 80000000

theorem pTest2Valid : pTest2.valid 1 = true ∧ pTest2.shaped 5 5 9 = true := by
  constructor <;> decide +kernel

end B26.Color.CoupledX
