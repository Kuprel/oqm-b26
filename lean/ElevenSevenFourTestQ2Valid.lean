import ElevenSevenFourTestQ2

/-!
# Positivity of the generated matrices
-/

namespace B26.Color.ElevenSevenFour

set_option maxRecDepth 65536
set_option maxHeartbeats 80000000

theorem qTest2Valid : qTest2.valid 1 = true ∧ qTest2.shaped 11 11 15 = true := by
  constructor <;> decide +kernel

end B26.Color.ElevenSevenFour
