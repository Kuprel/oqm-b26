import CoupledZTestS2

/-!
# Positivity of the generated matrices
-/

namespace B26.Color.CoupledZ

set_option maxRecDepth 65536
set_option maxHeartbeats 80000000

theorem sTest2Valid : sTest2.valid 1 = true ∧ sTest2.shaped 5 4 17 = true := by
  constructor <;> decide +kernel

end B26.Color.CoupledZ
