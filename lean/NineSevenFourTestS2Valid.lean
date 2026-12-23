import NineSevenFourTestS2

/-!
# Positivity of the generated matrices
-/

namespace B26.Color.NineSevenFour

set_option maxRecDepth 65536
set_option maxHeartbeats 80000000

theorem sTest2Valid : sTest2.valid 1 = true ∧ sTest2.shaped 9 7 11 = true := by
  constructor <;> decide +kernel

end B26.Color.NineSevenFour
