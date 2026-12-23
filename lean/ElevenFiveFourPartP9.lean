import ElevenFiveClasses
import ElevenFiveFourTestP1

/-!
# Generated part of the certificate
-/

namespace B26.Color.ElevenFiveFour

open ElevenFive

set_option maxRecDepth 65536
set_option maxHeartbeats 80000000

def pPart9 : Part where
  rows := [(pTest1,68), (pTest1,69), (pTest1,70)]
  code := 0x0

theorem pPart9Checked : fixedPart (2^1015) 1 1 11 classes pPart9 = true := by
  decide +kernel

end B26.Color.ElevenFiveFour
