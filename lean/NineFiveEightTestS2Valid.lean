import NineFiveEightTestS2

/-!
# Positivity of the generated matrices
-/

namespace B26.Color.NineFiveEight

set_option maxRecDepth 65536
set_option maxHeartbeats 80000000

theorem sTest2Valid : sTest2.valid 1 = true ∧ sTest2.shaped 9 5 13 = true := by
  constructor <;> decide +kernel

end B26.Color.NineFiveEight
