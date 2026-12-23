import ElevenFiveClasses
import EmptyCorner
import ElevenFiveFourTestP1Valid
import ElevenFiveFourPartP1
import ElevenFiveFourPartP2
import ElevenFiveFourPartP3
import ElevenFiveFourPartP4
import ElevenFiveFourPartP5
import ElevenFiveFourPartP6
import ElevenFiveFourPartP7
import ElevenFiveFourPartP8
import ElevenFiveFourPartP9
import ElevenFiveFourPartP10
import ElevenFiveFourPartP11
import ElevenFiveFourPartP12
import ElevenFiveFourPartP13
import ElevenFiveFourPartP14
import ElevenFiveFourPartP15
import ElevenFiveFourPartP16
import ElevenFiveFourTestQ1Valid
import ElevenFiveFourPartQ1
import ElevenFiveFourTestS1Valid
import ElevenFiveFourTestS2Valid
import ElevenFiveFourTestS3Valid
import ElevenFiveFourTestS4Valid
import ElevenFiveFourPartS1
import ElevenFiveFourPartS2
import ElevenFiveFourPartS3
import ElevenFiveFourPartS4
import ElevenFiveFourPartS5
import ElevenFiveFourPartS6
import ElevenFiveFourPartS7
import ElevenFiveFourPartS8
import ElevenFiveFourPartS9
import ElevenFiveFourPartS10
import ElevenFiveFourPartS11
import ElevenFiveFourPartS12
import ElevenFiveFourPartS13
import ElevenFiveFourPartS14
import ElevenFiveFourPartS15
import ElevenFiveFourPartS16
import ElevenFiveFourPartS17
import ElevenFiveFourPartS18
import ElevenFiveFourPartS19
import ElevenFiveFourPartS20
import ElevenFiveFourPartS21
import ElevenFiveFourPartS22
import ElevenFiveFourPartS23
import ElevenFiveFourPartS24
import ElevenFiveFourPartS25
import ElevenFiveFourPartS26
import ElevenFiveFourPartS27
import ElevenFiveFourPartS28
import ElevenFiveFourPartS29
import ElevenFiveFourPartS30
import ElevenFiveFourPartS31
import ElevenFiveFourPartS32
import ElevenFiveFourPartS33
import ElevenFiveFourPartS34
import ElevenFiveFourPartS35
import ElevenFiveFourPartS36
import ElevenFiveFourPartS37
import ElevenFiveFourPartS38
import ElevenFiveFourPartS39
import ElevenFiveFourPartS40
import ElevenFiveFourPartS41
import ElevenFiveFourPartS42
import ElevenFiveFourEmptyQ1
import ElevenFiveFourEmptyQ2
import ElevenFiveFourEmptyQ3
import ElevenFiveFourEmptyQ4
import ElevenFiveFourEmptyQ5
import ElevenFiveFourEmptyQ6
import ElevenFiveFourEmptyQ7

/-!
# Joining the parts
-/

namespace B26.Color.ElevenFiveFour

open ElevenFive

set_option maxRecDepth 65536
set_option maxHeartbeats 80000000

def ratioU : Coef := [7]
def ratioV : Coef := [2]
def weights : List Coef :=
    
    [[3148447035163286237193628833172753437404234999547653351847914986328226004880072447649821870311837322901007521560914869357216897804144369874894911976678962774875658719302594365879481008346103808000000000000],
    [316320188342115577150525629107522282259074641743561280427574990019157874866814665383450837060348483938924925038088935061561995977334381283869532299007266893448740849285404885578445303578624000000000000],
    [203653725568324605753773575565699423018395108140795640499826047160826946288518117231258132320408591847811309616140067070722876734053002070342577498568989094612857714544029075899828197075714048000000000000],
    [9965145424657388667120707622975898655344561236283474702684227301893970696282502949010591787933811675740592518433603241381755409237786044679131266211749847863624405552928548224291721900457984000000000000],
    [120573254838101478761673038747534435022787668304732354625514933000893168283385276232487873482457084924321750103231811803624997028860119186923710216908474726051882693797790200579971868524544000000000000],
    [21901721227578923815579856326764457512831549015093950587114938717390043596899594743373937267261627516296714403028265875299173937394465952519337655372916009596718942433852541619400099426729984000000000000],
    [], [], [], [], [], []]

def pTests : List PackedTest := [pTest1]
def pParts : List Part := [pPart1, pPart2, pPart3, pPart4, pPart5, pPart6, pPart7, pPart8, pPart9, pPart10, pPart11,
    pPart12, pPart13, pPart14, pPart15, pPart16]

theorem pCovers : covers pParts pTests := by
  unfold covers
  rfl

def qTests : List PackedTest := [qTest1]
def qParts : List Part := [qPart1]

theorem qCovers : covers qParts qTests := by
  unfold covers
  rfl

def sTests : List PackedTest := [sTest1, sTest2, sTest3, sTest4]
def sParts : List Part := [sPart1, sPart2, sPart3, sPart4, sPart5, sPart6, sPart7, sPart8, sPart9, sPart10, sPart11,
    sPart12, sPart13, sPart14, sPart15, sPart16, sPart17, sPart18, sPart19, sPart20, sPart21,
    sPart22, sPart23, sPart24, sPart25, sPart26, sPart27, sPart28, sPart29, sPart30, sPart31,
    sPart32, sPart33, sPart34, sPart35, sPart36, sPart37, sPart38, sPart39, sPart40, sPart41,
    sPart42]

theorem sCovers : covers sParts sTests := by
  unfold covers
  rfl

def qEmpty : List EmptyPart := [qEmpty1, qEmpty2, qEmpty3, qEmpty4, qEmpty5, qEmpty6, qEmpty7]

def sEmpty : List EmptyPart := []

theorem weightsValid : multipliers weights = true := by decide +kernel

theorem small : ((grid 11 11 5).all fun t => (gapTerm ratioU ratioV weights t).length.ble 1) = true := by
  decide +kernel

theorem total : agrees (partSum (2^1015) pParts + partSum (2^1015) qParts + partSum (2^1015) sParts + (emptySum (2^1015) qEmpty + emptySum (2^1015) sEmpty))
    (gapArray 1 classes ratioU ratioV weights) = true := by
  decide +kernel

open B26.Color in
theorem bound {n : ℕ} {P Q S : Poly Three} {F : ℝ} (h : Feasible 11 5 (4+0*n) P Q S F) :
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
      exact ⟨sTest1Valid, sTest2Valid, sTest3Valid, sTest4Valid⟩)
    pCovers qCovers sCovers
    (by
      simp only [pParts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
        and_true]
      exact ⟨pPart1Checked, pPart2Checked, pPart3Checked, pPart4Checked, pPart5Checked, pPart6Checked,
    pPart7Checked, pPart8Checked, pPart9Checked, pPart10Checked, pPart11Checked, pPart12Checked,
    pPart13Checked, pPart14Checked, pPart15Checked, pPart16Checked⟩)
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
    sPart37Checked, sPart38Checked, sPart39Checked, sPart40Checked, sPart41Checked, sPart42Checked⟩)
    (by
      simp only [qEmpty, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
        and_true]
      exact ⟨qEmpty1Checked, qEmpty2Checked, qEmpty3Checked, qEmpty4Checked, qEmpty5Checked, qEmpty6Checked,
    qEmpty7Checked⟩)
    (by simp [sEmpty])
    weightsValid small total

end B26.Color.ElevenFiveFour
