import ElevenFiveSixZTestQ2

/-!
# Positivity of the generated matrices
-/

namespace B26.Color.ElevenFiveSixZ

set_option maxRecDepth 65536
set_option maxHeartbeats 80000000

theorem qTest2Valid : qTest2.valid 1 = true ∧ qTest2.shaped 5 5 16 = true := by
  constructor <;> decide +kernel

end B26.Color.ElevenFiveSixZ
