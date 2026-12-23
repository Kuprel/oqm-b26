import ElevenSevenFourClasses
import ElevenSevenFourTestP1

/-!
# Generated part of the certificate
-/

namespace B26.Color.ElevenSevenFour

set_option maxRecDepth 65536
set_option maxHeartbeats 80000000

def pPart23 : Part where
  rows := [(pTest1,72)]
  code := 0x0

theorem pPart23Checked : fixedPart (2^1015) 1 1 11 classes pPart23 = true := by
  decide +kernel

end B26.Color.ElevenSevenFour
