import ElevenSevenFourClasses
import ElevenSevenFourTestP2

/-!
# Generated part of the certificate
-/

namespace B26.Color.ElevenSevenFour

set_option maxRecDepth 65536
set_option maxHeartbeats 80000000

def pPart40 : Part where
  rows := [(pTest2,29), (pTest2,30), (pTest2,31), (pTest2,32)]
  code := 0x0

theorem pPart40Checked : fixedPart (2^1015) 1 1 11 classes pPart40 = true := by
  decide +kernel

end B26.Color.ElevenSevenFour
