import ElevenSevenFourClasses
import ElevenSevenFourTestP2

/-!
# Generated part of the certificate
-/

namespace B26.Color.ElevenSevenFour

set_option maxRecDepth 65536
set_option maxHeartbeats 80000000

def pPart41 : Part where
  rows := [(pTest2,33), (pTest2,34)]
  code := 0x0

theorem pPart41Checked : fixedPart (2^1015) 1 1 11 classes pPart41 = true := by
  decide +kernel

end B26.Color.ElevenSevenFour
