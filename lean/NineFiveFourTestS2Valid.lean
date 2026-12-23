import NineFiveFourTestS2

/-!
# Positivity of the generated matrices
-/

namespace B26.Color.NineFiveFour

set_option maxRecDepth 65536
set_option maxHeartbeats 80000000

theorem sTest2Valid : sTest2.valid 1 = true ∧ sTest2.shaped 9 5 9 = true := by
  constructor <;> decide +kernel

end B26.Color.NineFiveFour
