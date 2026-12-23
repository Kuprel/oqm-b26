import ElevenFiveSixZTestS3

/-!
# Positivity of the generated matrices
-/

namespace B26.Color.ElevenFiveSixZ

set_option maxRecDepth 65536
set_option maxHeartbeats 80000000

theorem sTest3Valid : sTest3.valid 1 = true ∧ sTest3.shaped 5 6 17 = true := by
  constructor <;> decide +kernel

end B26.Color.ElevenFiveSixZ
