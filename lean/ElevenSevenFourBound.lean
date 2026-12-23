import ElevenSevenFourClasses
import EmptyCorner
import ElevenSevenFourTestP1Valid
import ElevenSevenFourTestP2Valid
import ElevenSevenFourPartP1
import ElevenSevenFourPartP2
import ElevenSevenFourPartP3
import ElevenSevenFourPartP4
import ElevenSevenFourPartP5
import ElevenSevenFourPartP6
import ElevenSevenFourPartP7
import ElevenSevenFourPartP8
import ElevenSevenFourPartP9
import ElevenSevenFourPartP10
import ElevenSevenFourPartP11
import ElevenSevenFourPartP12
import ElevenSevenFourPartP13
import ElevenSevenFourPartP14
import ElevenSevenFourPartP15
import ElevenSevenFourPartP16
import ElevenSevenFourPartP17
import ElevenSevenFourPartP18
import ElevenSevenFourPartP19
import ElevenSevenFourPartP20
import ElevenSevenFourPartP21
import ElevenSevenFourPartP22
import ElevenSevenFourPartP23
import ElevenSevenFourPartP24
import ElevenSevenFourPartP25
import ElevenSevenFourPartP26
import ElevenSevenFourPartP27
import ElevenSevenFourPartP28
import ElevenSevenFourPartP29
import ElevenSevenFourPartP30
import ElevenSevenFourPartP31
import ElevenSevenFourPartP32
import ElevenSevenFourPartP33
import ElevenSevenFourPartP34
import ElevenSevenFourPartP35
import ElevenSevenFourPartP36
import ElevenSevenFourPartP37
import ElevenSevenFourPartP38
import ElevenSevenFourPartP39
import ElevenSevenFourPartP40
import ElevenSevenFourPartP41
import ElevenSevenFourTestQ1Valid
import ElevenSevenFourTestQ2Valid
import ElevenSevenFourPartQ1
import ElevenSevenFourTestS1Valid
import ElevenSevenFourTestS2Valid
import ElevenSevenFourTestS3Valid
import ElevenSevenFourTestS4Valid
import ElevenSevenFourTestS5Valid
import ElevenSevenFourPartS1
import ElevenSevenFourPartS2
import ElevenSevenFourPartS3
import ElevenSevenFourPartS4
import ElevenSevenFourPartS5
import ElevenSevenFourPartS6
import ElevenSevenFourPartS7
import ElevenSevenFourPartS8
import ElevenSevenFourPartS9
import ElevenSevenFourPartS10
import ElevenSevenFourPartS11
import ElevenSevenFourPartS12
import ElevenSevenFourPartS13
import ElevenSevenFourPartS14
import ElevenSevenFourPartS15
import ElevenSevenFourPartS16
import ElevenSevenFourPartS17
import ElevenSevenFourPartS18
import ElevenSevenFourPartS19
import ElevenSevenFourPartS20
import ElevenSevenFourPartS21
import ElevenSevenFourPartS22
import ElevenSevenFourPartS23
import ElevenSevenFourPartS24
import ElevenSevenFourPartS25
import ElevenSevenFourPartS26
import ElevenSevenFourPartS27
import ElevenSevenFourPartS28
import ElevenSevenFourPartS29
import ElevenSevenFourPartS30
import ElevenSevenFourPartS31
import ElevenSevenFourPartS32
import ElevenSevenFourPartS33
import ElevenSevenFourPartS34
import ElevenSevenFourPartS35
import ElevenSevenFourPartS36
import ElevenSevenFourPartS37
import ElevenSevenFourPartS38
import ElevenSevenFourPartS39
import ElevenSevenFourPartS40
import ElevenSevenFourPartS41
import ElevenSevenFourPartS42
import ElevenSevenFourPartS43
import ElevenSevenFourPartS44
import ElevenSevenFourPartS45
import ElevenSevenFourPartS46
import ElevenSevenFourPartS47
import ElevenSevenFourPartS48
import ElevenSevenFourPartS49
import ElevenSevenFourPartS50
import ElevenSevenFourPartS51
import ElevenSevenFourPartS52
import ElevenSevenFourPartS53
import ElevenSevenFourEmptyQ1
import ElevenSevenFourEmptyQ2
import ElevenSevenFourEmptyQ3
import ElevenSevenFourEmptyQ4
import ElevenSevenFourEmptyQ5
import ElevenSevenFourEmptyQ6
import ElevenSevenFourEmptyQ7

/-!
# Joining the parts
-/

namespace B26.Color.ElevenSevenFour

set_option maxRecDepth 65536
set_option maxHeartbeats 80000000

def ratioU : Coef := [14]
def ratioV : Coef := [3]
def weights : List Coef :=
    
    [[101067452150533971902956320878171814946554858721124999500272357174200748502225937454681538925759027308967132096429045827148125264315718644026648183805149753971403280078602240000000000],
    [1901490042068155442523490239540481298959774615187776899771254114962230034483090025481514168733512682376585820966536727397695936965246330522978065199200682989791304786903040000000000],
    [4274788473731072009649587542564549045677757360714880444159101259927397080673084062053994842714714511270738864387044547792060762174319093427054421626033593989101980808642560000000000],
    [51773361916884158315497134733511424408998651541061490093133414112493912018404561731843792604731684275334490767285685896962889172704525233423259259733042876581203148800000000000],
    [64268209980557236143346681561231946921422006459710718149847285301185734001829342589076708367656941928502743932654205104288238819210018287052003581020106432909850705920000000000],
    [345889796900551385169223739492184446323483896498592217871382708099350602474831650908988068505188535283726934550060691006048722555432044415435349047957038940798062019215360000000000],
    [], [], [], [], [], []]

def pTests : List PackedTest := [pTest1, pTest2]
def pParts : List Part := [pPart1, pPart2, pPart3, pPart4, pPart5, pPart6, pPart7, pPart8, pPart9, pPart10, pPart11,
    pPart12, pPart13, pPart14, pPart15, pPart16, pPart17, pPart18, pPart19, pPart20, pPart21,
    pPart22, pPart23, pPart24, pPart25, pPart26, pPart27, pPart28, pPart29, pPart30, pPart31,
    pPart32, pPart33, pPart34, pPart35, pPart36, pPart37, pPart38, pPart39, pPart40, pPart41]

theorem pCovers : covers pParts pTests := by
  unfold covers
  rfl

def qTests : List PackedTest := [qTest1, qTest2]
def qParts : List Part := [qPart1]

theorem qCovers : covers qParts qTests := by
  unfold covers
  rfl

def sTests : List PackedTest := [sTest1, sTest2, sTest3, sTest4, sTest5]
def sParts : List Part := [sPart1, sPart2, sPart3, sPart4, sPart5, sPart6, sPart7, sPart8, sPart9, sPart10, sPart11,
    sPart12, sPart13, sPart14, sPart15, sPart16, sPart17, sPart18, sPart19, sPart20, sPart21,
    sPart22, sPart23, sPart24, sPart25, sPart26, sPart27, sPart28, sPart29, sPart30, sPart31,
    sPart32, sPart33, sPart34, sPart35, sPart36, sPart37, sPart38, sPart39, sPart40, sPart41,
    sPart42, sPart43, sPart44, sPart45, sPart46, sPart47, sPart48, sPart49, sPart50, sPart51,
    sPart52, sPart53]

theorem sCovers : covers sParts sTests := by
  unfold covers
  rfl

def qEmpty : List EmptyPart := [qEmpty1, qEmpty2, qEmpty3, qEmpty4, qEmpty5, qEmpty6, qEmpty7]

def sEmpty : List EmptyPart := []

theorem weightsValid : multipliers weights = true := by decide +kernel

theorem small : ((grid 11 11 7).all fun t => (gapTerm ratioU ratioV weights t).length.ble 1) = true := by
  decide +kernel

theorem total : agrees (partSum (2^1015) pParts + partSum (2^1015) qParts + partSum (2^1015) sParts + (emptySum (2^1015) qEmpty + emptySum (2^1015) sEmpty))
    (gapArray 1 classes ratioU ratioV weights) = true := by
  decide +kernel

open B26.Color in
theorem bound {n : ℕ} {P Q S : Poly Three} {F : ℝ} (h : Feasible 11 7 (4+0*n) P Q S F) :
    Coef.at' (n:ℝ) ratioV * F ≤ Coef.at' (n:ℝ) ratioU :=
  fixed_le (B := (2^1015)) (K := 1) (L := 3) (R := 1) classesValid h (by decide) (by decide) (by decide) (by decide)
    (by decide) (by unfold Room; decide)
    (by
      simp only [pTests, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
        and_true]
      exact ⟨pTest1Valid, pTest2Valid⟩)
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
      exact ⟨pPart1Checked, pPart2Checked, pPart3Checked, pPart4Checked, pPart5Checked, pPart6Checked,
    pPart7Checked, pPart8Checked, pPart9Checked, pPart10Checked, pPart11Checked, pPart12Checked,
    pPart13Checked, pPart14Checked, pPart15Checked, pPart16Checked, pPart17Checked, pPart18Checked,
    pPart19Checked, pPart20Checked, pPart21Checked, pPart22Checked, pPart23Checked, pPart24Checked,
    pPart25Checked, pPart26Checked, pPart27Checked, pPart28Checked, pPart29Checked, pPart30Checked,
    pPart31Checked, pPart32Checked, pPart33Checked, pPart34Checked, pPart35Checked, pPart36Checked,
    pPart37Checked, pPart38Checked, pPart39Checked, pPart40Checked, pPart41Checked⟩)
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
    sPart19Checked, sPart20Checked, sPart21Checked, sPart22Checked, sPart23Checked, sPart24Checked,
    sPart25Checked, sPart26Checked, sPart27Checked, sPart28Checked, sPart29Checked, sPart30Checked,
    sPart31Checked, sPart32Checked, sPart33Checked, sPart34Checked, sPart35Checked, sPart36Checked,
    sPart37Checked, sPart38Checked, sPart39Checked, sPart40Checked, sPart41Checked, sPart42Checked,
    sPart43Checked, sPart44Checked, sPart45Checked, sPart46Checked, sPart47Checked, sPart48Checked,
    sPart49Checked, sPart50Checked, sPart51Checked, sPart52Checked, sPart53Checked⟩)
    (by
      simp only [qEmpty, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
        and_true]
      exact ⟨qEmpty1Checked, qEmpty2Checked, qEmpty3Checked, qEmpty4Checked, qEmpty5Checked, qEmpty6Checked,
    qEmpty7Checked⟩)
    (by simp [sEmpty])
    weightsValid small total

end B26.Color.ElevenSevenFour
