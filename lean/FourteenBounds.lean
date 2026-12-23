import SevenSevenFourBound
import SevenSevenSixBound
import SevenSevenEightBound
import NineFiveFourBound
import NineFiveSixBound
import NineFiveEightBound
import RatioForms

/-!
# The bounds for fourteen particles and four, six or eight holes

Each case has its own integer certificate.
-/

namespace B26.Color
open B26.Fock

theorem sharp_seven_seven_four : Sharp 7 7 4 := by
  intro P Q S F h
  have b := fixed_ratio (by decide) (SevenSevenFour.bound (n := 0) (by simpa using h))
  refine b.trans (le_of_eq ?_)
  norm_num [yang, fac, Nat.factorial]

theorem sharp_seven_seven_six : Sharp 7 7 6 := by
  intro P Q S F h
  have b := fixed_ratio (by decide) (SevenSevenSix.bound (n := 0) (by simpa using h))
  refine b.trans (le_of_eq ?_)
  norm_num [yang, fac, Nat.factorial]

theorem sharp_seven_seven_eight : Sharp 7 7 8 := by
  intro P Q S F h
  have b := fixed_ratio (by decide) (SevenSevenEight.bound (n := 0) (by simpa using h))
  refine b.trans (le_of_eq ?_)
  norm_num [yang, fac, Nat.factorial]

theorem sharp_nine_five_four : Sharp 9 5 4 := by
  intro P Q S F h
  have b := fixed_ratio (by decide) (NineFiveFour.bound (n := 0) (by simpa using h))
  refine b.trans (le_of_eq ?_)
  norm_num [yang, fac, Nat.factorial]

theorem sharp_nine_five_six : Sharp 9 5 6 := by
  intro P Q S F h
  have b := fixed_ratio (by decide) (NineFiveSix.bound (n := 0) (by simpa using h))
  refine b.trans (le_of_eq ?_)
  norm_num [yang, fac, Nat.factorial]

theorem sharp_nine_five_eight : Sharp 9 5 8 := by
  intro P Q S F h
  have b := fixed_ratio (by decide) (NineFiveEight.bound (n := 0) (by simpa using h))
  refine b.trans (le_of_eq ?_)
  norm_num [yang, fac, Nat.factorial]

end B26.Color
