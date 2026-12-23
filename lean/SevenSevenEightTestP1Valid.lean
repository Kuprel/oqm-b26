import SevenSevenEightTestP1

/-!
# Positivity of the generated matrices
-/

namespace B26.Color.SevenSevenEight

set_option maxRecDepth 65536
set_option maxHeartbeats 80000000

theorem pTest1Valid : pTest1.valid 1 = true ∧ pTest1.shaped 7 7 7 = true := by
  constructor <;> decide +kernel

end B26.Color.SevenSevenEight
