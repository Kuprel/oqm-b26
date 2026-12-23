import ElevenSevenFourTestP2

/-!
# Positivity of the generated matrices
-/

namespace B26.Color.ElevenSevenFour

set_option maxRecDepth 65536
set_option maxHeartbeats 80000000

theorem pTest2Valid : pTest2.valid 1 = true ∧ pTest2.shaped 11 11 7 = true := by
  constructor <;> decide +kernel

end B26.Color.ElevenSevenFour
