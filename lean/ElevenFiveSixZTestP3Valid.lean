import ElevenFiveSixZTestP3

/-!
# Positivity of the generated matrices
-/

namespace B26.Color.ElevenFiveSixZ

set_option maxRecDepth 65536
set_option maxHeartbeats 80000000

theorem pTest3Valid : pTest3.valid 1 = true ∧ pTest3.shaped 5 5 6 = true := by
  constructor <;> decide +kernel

end B26.Color.ElevenFiveSixZ
