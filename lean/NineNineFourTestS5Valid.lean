import NineNineFourTestS5

/-!
# Positivity of the generated matrices
-/

namespace B26.Color.NineNineFour

set_option maxRecDepth 65536
set_option maxHeartbeats 80000000

theorem sTest5Valid : sTest5.valid 1 = true ∧ sTest5.shaped 9 9 13 = true := by
  constructor <;> decide +kernel

end B26.Color.NineNineFour
