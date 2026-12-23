import NineSevenClasses
import NineSevenFourTestP1

/-!
# Generated part of the certificate
-/

namespace B26.Color.NineSevenFour

open NineSeven

set_option maxRecDepth 65536
set_option maxHeartbeats 80000000

def pPart2 : Part where
  rows := [(pTest1,22), (pTest1,23), (pTest1,24), (pTest1,25), (pTest1,26)]
  code := 0x0

theorem pPart2Checked : fixedPart (2^1015) 1 1 9 classes pPart2 = true := by
  decide +kernel

end B26.Color.NineSevenFour
