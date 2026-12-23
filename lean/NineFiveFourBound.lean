import NineFiveClasses
import EmptyCorner
import NineFiveFourTestP1Valid
import NineFiveFourPartP1
import NineFiveFourTestQ1Valid
import NineFiveFourTestQ2Valid
import NineFiveFourPartQ1
import NineFiveFourTestS1Valid
import NineFiveFourTestS2Valid
import NineFiveFourTestS3Valid
import NineFiveFourPartS1
import NineFiveFourPartS2
import NineFiveFourPartS3
import NineFiveFourPartS4
import NineFiveFourPartS5
import NineFiveFourPartS6
import NineFiveFourPartS7
import NineFiveFourPartS8
import NineFiveFourPartS9
import NineFiveFourPartS10
import NineFiveFourPartS11
import NineFiveFourEmptyQ1
import NineFiveFourEmptyQ2
import NineFiveFourEmptyQ3

/-!
# Joining the parts
-/

namespace B26.Color.NineFiveFour

open NineFive

set_option maxRecDepth 65536
set_option maxHeartbeats 80000000

def ratioU : Coef := [45]
def ratioV : Coef := [14]
def weights : List Coef :=
    
    [[323328264977151977853703711011470544839859471117865576827092709883256190410040567972753643495489536000000],
    [43966164944139987707791177008920936418093330079294559292599127020090089032027019917668093263872000000],
    [14072553934466856057397232804240631629976587000722406058292770378195460867082663881050215594065920000000],
    [5628288817303712553112505524100775797776624669710217106724109432279931279504409384695620108812288000000],
    [4031461657032721771374965181097310566456620200592606078731741639280664055843523724628779276959744000000],
    [], [], [], [], []]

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

def sTests : List PackedTest := [sTest1, sTest2, sTest3]
def sParts : List Part := [sPart1, sPart2, sPart3, sPart4, sPart5, sPart6, sPart7, sPart8, sPart9, sPart10, sPart11]

theorem sCovers : covers sParts sTests := by
  unfold covers
  rfl

def qEmpty : List EmptyPart := [qEmpty1, qEmpty2, qEmpty3]

def sEmpty : List EmptyPart := []

theorem weightsValid : multipliers weights = true := by decide +kernel

theorem small : ((grid 9 9 5).all fun t => (gapTerm ratioU ratioV weights t).length.ble 1) = true := by
  decide +kernel

theorem total : agrees (partSum (2^1015) pParts + partSum (2^1015) qParts + partSum (2^1015) sParts + (emptySum (2^1015) qEmpty + emptySum (2^1015) sEmpty))
    (gapArray 1 classes ratioU ratioV weights) = true := by
  decide +kernel

open B26.Color in
theorem bound {n : ℕ} {P Q S : Poly Three} {F : ℝ} (h : Feasible 9 5 (4+0*n) P Q S F) :
    Coef.at' (n:ℝ) ratioV * F ≤ Coef.at' (n:ℝ) ratioU :=
  fixed_le (B := (2^1015)) (K := 1) (L := 3) (R := 1) classesValid h (by decide) (by decide) (by decide) (by decide)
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
      exact ⟨sTest1Valid, sTest2Valid, sTest3Valid⟩)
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
    sPart7Checked, sPart8Checked, sPart9Checked, sPart10Checked, sPart11Checked⟩)
    (by
      simp only [qEmpty, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
        and_true]
      exact ⟨qEmpty1Checked, qEmpty2Checked, qEmpty3Checked⟩)
    (by simp [sEmpty])
    weightsValid small total

end B26.Color.NineFiveFour
