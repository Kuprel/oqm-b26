import NineSevenFourBound
import NineSevenSixBound
import RatioForms

/-!
# Nine against seven with four or six holes

Each case has its own integer certificate.
-/

namespace B26.Color
open B26.Fock

theorem sharp_nine_seven_four : Sharp 9 7 4 := by
  intro P Q S F h
  have b := fixed_ratio (by decide) (NineSevenFour.bound (n := 0) (by simpa using h))
  refine b.trans (le_of_eq ?_)
  norm_num [yang, fac, Nat.factorial]

theorem sharp_nine_seven_six : Sharp 9 7 6 := by
  intro P Q S F h
  have b := fixed_ratio (by decide) (NineSevenSix.bound (n := 0) (by simpa using h))
  refine b.trans (le_of_eq ?_)
  norm_num [yang, fac, Nat.factorial]

end B26.Color
