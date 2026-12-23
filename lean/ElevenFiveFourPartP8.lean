import ElevenFiveClasses
import ElevenFiveFourTestP1

/-!
# Generated part of the certificate
-/

namespace B26.Color.ElevenFiveFour

open ElevenFive

set_option maxRecDepth 65536
set_option maxHeartbeats 80000000

def pPart8 : Part where
  rows := [(pTest1,65), (pTest1,66), (pTest1,67)]
  code := 0x0

theorem pPart8Checked : fixedPart (2^1015) 1 1 11 classes pPart8 = true := by
  decide +kernel

end B26.Color.ElevenFiveFour
