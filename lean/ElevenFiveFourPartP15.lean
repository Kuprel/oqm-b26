import ElevenFiveClasses
import ElevenFiveFourTestP1

/-!
# Generated part of the certificate
-/

namespace B26.Color.ElevenFiveFour

open ElevenFive

set_option maxRecDepth 65536
set_option maxHeartbeats 80000000

def pPart15 : Part where
  rows := [(pTest1,82), (pTest1,83)]
  code := 0x0

theorem pPart15Checked : fixedPart (2^1015) 1 1 11 classes pPart15 = true := by
  decide +kernel

end B26.Color.ElevenFiveFour
