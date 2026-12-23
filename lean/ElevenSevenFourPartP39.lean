import ElevenSevenFourClasses
import ElevenSevenFourTestP2

/-!
# Generated part of the certificate
-/

namespace B26.Color.ElevenSevenFour

set_option maxRecDepth 65536
set_option maxHeartbeats 80000000

def pPart39 : Part where
  rows := [(pTest2,26), (pTest2,27), (pTest2,28)]
  code := 0x0

theorem pPart39Checked : fixedPart (2^1015) 1 1 11 classes pPart39 = true := by
  decide +kernel

end B26.Color.ElevenSevenFour
