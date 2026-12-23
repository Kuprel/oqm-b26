import ElevenFiveClasses
import ElevenFiveFourTestP1

/-!
# Generated part of the certificate
-/

namespace B26.Color.ElevenFiveFour

open ElevenFive

set_option maxRecDepth 65536
set_option maxHeartbeats 80000000

def pPart13 : Part where
  rows := [(pTest1,78), (pTest1,79), (pTest1,80)]
  code := 0x0

theorem pPart13Checked : fixedPart (2^1015) 1 1 11 classes pPart13 = true := by
  decide +kernel

end B26.Color.ElevenFiveFour
