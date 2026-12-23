import ElevenSevenFourBound
import NineNineFourBound
import RatioForms

/-!
# Eleven against seven and nine against nine, with four holes

Each case has its own integer certificate.
-/

namespace B26.Color
open B26.Fock

theorem sharp_eleven_seven_four : Sharp 11 7 4 := by
  intro P Q S F h
  have b := fixed_ratio (by decide) (ElevenSevenFour.bound (n := 0) (by simpa using h))
  refine b.trans (le_of_eq ?_)
  norm_num [yang, fac, Nat.factorial]

theorem sharp_nine_nine_four : Sharp 9 9 4 := by
  intro P Q S F h
  have b := fixed_ratio (by decide) (NineNineFour.bound (n := 0) (by simpa using h))
  refine b.trans (le_of_eq ?_)
  norm_num [yang, fac, Nat.factorial]

end B26.Color
