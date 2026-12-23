import NineSevenSixTestQ3

/-!
# Positivity of the generated matrices
-/

namespace B26.Color.NineSevenSix

set_option maxRecDepth 65536
set_option maxHeartbeats 80000000

theorem qTest3Valid : qTest3.valid 1 = true ∧ qTest3.shaped 9 9 15 = true := by
  constructor <;> decide +kernel

end B26.Color.NineSevenSix
