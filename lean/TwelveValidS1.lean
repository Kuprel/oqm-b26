import SizeGap
import TwelveTestsS1

/-!
# Twelve particles, positivity of the large test

The matrices are a square plus a diagonally dominant remainder.
-/

namespace B26.Color.AllSizes.Twelve

set_option maxHeartbeats 80000000
set_option maxRecDepth 65536

theorem s1Valid : growTests 7 11 s1Tests = true := by decide +kernel

end B26.Color.AllSizes.Twelve
