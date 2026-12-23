import NineSevenClasses
import EmptyCorner
import NineSevenFourTestP1Valid
import NineSevenFourPartP1
import NineSevenFourPartP2
import NineSevenFourTestQ1Valid
import NineSevenFourPartQ1
import NineSevenFourTestS1Valid
import NineSevenFourTestS2Valid
import NineSevenFourPartS1
import NineSevenFourPartS2
import NineSevenFourPartS3
import NineSevenFourPartS4
import NineSevenFourPartS5
import NineSevenFourPartS6
import NineSevenFourPartS7
import NineSevenFourPartS8
import NineSevenFourPartS9
import NineSevenFourPartS10
import NineSevenFourPartS11
import NineSevenFourPartS12
import NineSevenFourPartS13
import NineSevenFourPartS14
import NineSevenFourPartS15
import NineSevenFourPartS16
import NineSevenFourPartS17
import NineSevenFourPartS18
import NineSevenFourPartS19
import NineSevenFourPartS20
import NineSevenFourEmptyQ1
import NineSevenFourEmptyQ2
import NineSevenFourEmptyQ3

/-!
# Joining the parts
-/

namespace B26.Color.NineSevenFour

open NineSeven

set_option maxRecDepth 65536
set_option maxHeartbeats 80000000

def ratioU : Coef := [25]
def ratioV : Coef := [6]
def weights : List Coef :=
    
    [[307912374515654511542144085337328906464906732386627794400704812862745989503142800281526278063010922037140822052630992823937830639736776673690265201571280723334113391270214625279982174208000000000000000],
    [880066079485398200881600494302736473358344067100901403011054745701838045907913421280992432543487079500610744850227273102646605255820736698995134143705535064167380548061098759386300416000000000000000],
    [10967426877041021957269479639988758610710249609161602617081788013972109827353996917146951167607196420311357990144114481492423602633956947004883378172952939311101416100574769746972508160000000000000000],
    [9818792477617138411102500843970357013588205648310542286350356505675564625466792084936778550487395180364154120278706657917922063560848071472669306264229177247837003884969543036043264000000000000000],
    [2877815373486268264792968703488937218562313725257000086443856993789438016687759982214940817432662144750573277878710820331244197057792487846303901955549221911608878502509706126622195712000000000000000],
    [], [], [], [], []]

def pTests : List PackedTest := [pTest1]
def pParts : List Part := [pPart1, pPart2]

theorem pCovers : covers pParts pTests := by
  unfold covers
  rfl

def qTests : List PackedTest := [qTest1]
def qParts : List Part := [qPart1]

theorem qCovers : covers qParts qTests := by
  unfold covers
  rfl

def sTests : List PackedTest := [sTest1, sTest2]
def sParts : List Part := [sPart1, sPart2, sPart3, sPart4, sPart5, sPart6, sPart7, sPart8, sPart9, sPart10, sPart11,
    sPart12, sPart13, sPart14, sPart15, sPart16, sPart17, sPart18, sPart19, sPart20]

theorem sCovers : covers sParts sTests := by
  unfold covers
  rfl

def qEmpty : List EmptyPart := [qEmpty1, qEmpty2, qEmpty3]

def sEmpty : List EmptyPart := []

theorem weightsValid : multipliers weights = true := by decide +kernel

theorem small : ((grid 9 9 7).all fun t => (gapTerm ratioU ratioV weights t).length.ble 1) = true := by
  decide +kernel

theorem total : agrees (partSum (2^1015) pParts + partSum (2^1015) qParts + partSum (2^1015) sParts + (emptySum (2^1015) qEmpty + emptySum (2^1015) sEmpty))
    (gapArray 1 classes ratioU ratioV weights) = true := by
  decide +kernel

open B26.Color in
theorem bound {n : ℕ} {P Q S : Poly Three} {F : ℝ} (h : Feasible 9 7 (4+0*n) P Q S F) :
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
      exact qTest1Valid)
    (by
      simp only [sTests, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
        and_true]
      exact ⟨sTest1Valid, sTest2Valid⟩)
    pCovers qCovers sCovers
    (by
      simp only [pParts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
        and_true]
      exact ⟨pPart1Checked, pPart2Checked⟩)
    (by
      simp only [qParts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
        and_true]
      exact qPart1Checked)
    (by
      simp only [sParts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
        and_true]
      exact ⟨sPart1Checked, sPart2Checked, sPart3Checked, sPart4Checked, sPart5Checked, sPart6Checked,
    sPart7Checked, sPart8Checked, sPart9Checked, sPart10Checked, sPart11Checked, sPart12Checked,
    sPart13Checked, sPart14Checked, sPart15Checked, sPart16Checked, sPart17Checked, sPart18Checked,
    sPart19Checked, sPart20Checked⟩)
    (by
      simp only [qEmpty, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
        and_true]
      exact ⟨qEmpty1Checked, qEmpty2Checked, qEmpty3Checked⟩)
    (by simp [sEmpty])
    weightsValid small total

end B26.Color.NineSevenFour
