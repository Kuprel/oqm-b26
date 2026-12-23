import NineFiveEightTestS4

/-!
# Positivity of the generated matrices
-/

namespace B26.Color.NineFiveEight

set_option maxRecDepth 65536
set_option maxHeartbeats 80000000

theorem sTest4Valid : sTest4.valid 1 = true ∧ sTest4.shaped 9 5 13 = true := by
  constructor <;> decide +kernel

end B26.Color.NineFiveEight
