import ElevenFiveFourBound
import RatioForms

/-!
# Eleven against five with four holes

The case has its own integer certificate.
-/

namespace B26.Color
open B26.Fock

theorem sharp_eleven_five_four : Sharp 11 5 4 := by
  intro P Q S F h
  have b := fixed_ratio (by decide) (ElevenFiveFour.bound (n := 0) (by simpa using h))
  refine b.trans (le_of_eq ?_)
  norm_num [yang, fac, Nat.factorial]

end B26.Color
