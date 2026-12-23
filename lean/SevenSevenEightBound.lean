import SevenSevenClasses
import EmptyCorner
import SevenSevenEightTestP1Valid
import SevenSevenEightPartP1
import SevenSevenEightTestQ1Valid
import SevenSevenEightTestQ2Valid
import SevenSevenEightPartQ1
import SevenSevenEightTestS1Valid
import SevenSevenEightTestS2Valid
import SevenSevenEightTestS3Valid
import SevenSevenEightTestS4Valid
import SevenSevenEightTestS5Valid
import SevenSevenEightPartS1
import SevenSevenEightPartS2
import SevenSevenEightPartS3
import SevenSevenEightPartS4
import SevenSevenEightPartS5
import SevenSevenEightPartS6
import SevenSevenEightPartS7
import SevenSevenEightPartS8
import SevenSevenEightPartS9

/-!
# Joining the parts
-/

namespace B26.Color.SevenSevenEight

open SevenSeven

set_option maxRecDepth 65536
set_option maxHeartbeats 80000000

def ratioU : Coef := [35]
def ratioV : Coef := [6]
def weights : List Coef :=
    
    [[58550008983835484174587172525003981523141504040988978679105855798337974145999057354570973036699279560050222934917120000000000],
    [87253900106463599112994692880028724375494946048154290709417460157458072764175520712485511371631325943909315379200000000000],
    [7922620340247050104673589366083367010434782075268128369156014826778121671262274174261698431913182524790131964641280000000000],
    [2009349566348292653872710297074941786480408599631385577497890138118965064366366775282780661070725989189857256407040000000000],
    [], [], [], []]

def pTests : List PackedTest := [pTest1]
def pParts : List Part := [pPart1]

theorem pCovers : covers pParts pTests := by
  unfold covers
  rfl

def qTests : List PackedTest := [qTest1, qTest2]
def qParts : List Part := [qPart1]

theorem qCovers : covers qParts qTests := by
  unfold covers
  rfl

def sTests : List PackedTest := [sTest1, sTest2, sTest3, sTest4, sTest5]
def sParts : List Part := [sPart1, sPart2, sPart3, sPart4, sPart5, sPart6, sPart7, sPart8, sPart9]

theorem sCovers : covers sParts sTests := by
  unfold covers
  rfl

def qEmpty : List EmptyPart := []

def sEmpty : List EmptyPart := []

theorem weightsValid : multipliers weights = true := by decide +kernel

theorem small : ((grid 7 7 7).all fun t => (gapTerm ratioU ratioV weights t).length.ble 1) = true := by
  decide +kernel

theorem total : agrees (partSum (2^1015) pParts + partSum (2^1015) qParts + partSum (2^1015) sParts + (emptySum (2^1015) qEmpty + emptySum (2^1015) sEmpty))
    (gapArray 1 classes ratioU ratioV weights) = true := by
  decide +kernel

open B26.Color in
theorem bound {n : ℕ} {P Q S : Poly Three} {F : ℝ} (h : Feasible 7 7 (8+0*n) P Q S F) :
    Coef.at' (n:ℝ) ratioV * F ≤ Coef.at' (n:ℝ) ratioU :=
  fixed_le (B := (2^1015)) (K := 1) (L := 2) (R := 1) classesValid h (by decide) (by decide) (by decide) (by decide)
    (by decide) (by unfold Room; decide)
    (by
      simp only [pTests, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
        and_true]
      exact pTest1Valid)
    (by
      simp only [qTests, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
        and_true]
      exact ⟨qTest1Valid, qTest2Valid⟩)
    (by
      simp only [sTests, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
        and_true]
      exact ⟨sTest1Valid, sTest2Valid, sTest3Valid, sTest4Valid, sTest5Valid⟩)
    pCovers qCovers sCovers
    (by
      simp only [pParts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
        and_true]
      exact pPart1Checked)
    (by
      simp only [qParts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
        and_true]
      exact qPart1Checked)
    (by
      simp only [sParts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
        and_true]
      exact ⟨sPart1Checked, sPart2Checked, sPart3Checked, sPart4Checked, sPart5Checked, sPart6Checked,
    sPart7Checked, sPart8Checked, sPart9Checked⟩)
    (by simp [qEmpty])
    (by simp [sEmpty])
    weightsValid small total

end B26.Color.SevenSevenEight
