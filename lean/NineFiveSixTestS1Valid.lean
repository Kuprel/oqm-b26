import NineFiveSixTestS1

/-!
# Positivity of the generated matrices
-/

namespace B26.Color.NineFiveSix

set_option maxRecDepth 65536
set_option maxHeartbeats 80000000

theorem sTest1Valid : sTest1.valid 1 = true ∧ sTest1.shaped 9 5 11 = true := by
  constructor <;> decide +kernel

end B26.Color.NineFiveSix
