import NineSevenSixTestS6

/-!
# Positivity of the generated matrices
-/

namespace B26.Color.NineSevenSix

set_option maxRecDepth 65536
set_option maxHeartbeats 80000000

theorem sTest6Valid : sTest6.valid 1 = true ∧ sTest6.shaped 9 7 13 = true := by
  constructor <;> decide +kernel

end B26.Color.NineSevenSix
