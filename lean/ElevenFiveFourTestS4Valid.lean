import ElevenFiveFourTestS4

/-!
# Positivity of the generated matrices
-/

namespace B26.Color.ElevenFiveFour

set_option maxRecDepth 65536
set_option maxHeartbeats 80000000

theorem sTest4Valid : sTest4.valid 1 = true ∧ sTest4.shaped 11 5 9 = true := by
  constructor <;> decide +kernel

end B26.Color.ElevenFiveFour
