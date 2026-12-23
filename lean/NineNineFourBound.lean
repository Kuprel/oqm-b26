import NineNineFourClasses
import EmptyCorner
import NineNineFourTestP1Valid
import NineNineFourPartP1
import NineNineFourPartP2
import NineNineFourPartP3
import NineNineFourPartP4
import NineNineFourPartP5
import NineNineFourPartP6
import NineNineFourPartP7
import NineNineFourPartP8
import NineNineFourPartP9
import NineNineFourPartP10
import NineNineFourPartP11
import NineNineFourPartP12
import NineNineFourPartP13
import NineNineFourPartP14
import NineNineFourPartP15
import NineNineFourPartP16
import NineNineFourPartP17
import NineNineFourTestQ1Valid
import NineNineFourTestQ2Valid
import NineNineFourPartQ1
import NineNineFourPartQ2
import NineNineFourTestS1Valid
import NineNineFourTestS2Valid
import NineNineFourTestS3Valid
import NineNineFourTestS4Valid
import NineNineFourTestS5Valid
import NineNineFourPartS1
import NineNineFourPartS2
import NineNineFourPartS3
import NineNineFourPartS4
import NineNineFourPartS5
import NineNineFourPartS6
import NineNineFourPartS7
import NineNineFourPartS8
import NineNineFourPartS9
import NineNineFourPartS10
import NineNineFourPartS11
import NineNineFourPartS12
import NineNineFourPartS13
import NineNineFourPartS14
import NineNineFourPartS15
import NineNineFourPartS16
import NineNineFourPartS17
import NineNineFourPartS18
import NineNineFourPartS19
import NineNineFourPartS20
import NineNineFourPartS21
import NineNineFourPartS22
import NineNineFourPartS23
import NineNineFourPartS24
import NineNineFourPartS25
import NineNineFourPartS26
import NineNineFourPartS27
import NineNineFourPartS28
import NineNineFourPartS29
import NineNineFourPartS30
import NineNineFourPartS31
import NineNineFourPartS32
import NineNineFourPartS33
import NineNineFourPartS34
import NineNineFourPartS35
import NineNineFourPartS36
import NineNineFourPartS37
import NineNineFourPartS38
import NineNineFourPartS39
import NineNineFourPartS40
import NineNineFourPartS41
import NineNineFourPartS42
import NineNineFourPartS43
import NineNineFourPartS44
import NineNineFourPartS45
import NineNineFourPartS46
import NineNineFourPartS47
import NineNineFourPartS48
import NineNineFourPartS49
import NineNineFourPartS50
import NineNineFourPartS51
import NineNineFourPartS52
import NineNineFourPartS53
import NineNineFourPartS54
import NineNineFourPartS55
import NineNineFourPartS56
import NineNineFourPartS57
import NineNineFourPartS58
import NineNineFourPartS59
import NineNineFourPartS60
import NineNineFourPartS61
import NineNineFourPartS62
import NineNineFourPartS63
import NineNineFourPartS64
import NineNineFourPartS65
import NineNineFourPartS66
import NineNineFourPartS67
import NineNineFourPartS68
import NineNineFourPartS69
import NineNineFourPartS70
import NineNineFourPartS71
import NineNineFourPartS72
import NineNineFourPartS73
import NineNineFourPartS74
import NineNineFourPartS75
import NineNineFourPartS76
import NineNineFourPartS77
import NineNineFourPartS78
import NineNineFourPartS79
import NineNineFourPartS80
import NineNineFourPartS81
import NineNineFourPartS82
import NineNineFourPartS83
import NineNineFourPartS84
import NineNineFourPartS85
import NineNineFourPartS86
import NineNineFourPartS87
import NineNineFourPartS88
import NineNineFourPartS89
import NineNineFourPartS90
import NineNineFourPartS91
import NineNineFourPartS92
import NineNineFourPartS93
import NineNineFourPartS94
import NineNineFourEmptyQ1
import NineNineFourEmptyQ2
import NineNineFourEmptyQ3

/-!
# Joining the parts
-/

namespace B26.Color.NineNineFour

set_option maxRecDepth 65536
set_option maxHeartbeats 80000000

def ratioU : Coef := [5]
def ratioV : Coef := [1]
def weights : List Coef :=
    
    [[1991645319164719540173370913198441621805062196551217741494058210182004564968318644828035284931004500638496056261214164825991473431965280542193090560000000000],
    [310767237592722168830507067093682561267443104432482683792339505333227849300714542972808094468371719112299159476524934737389735919241410065203200000000000],
    [112513278385077623389797325831396748633663005012286198762856487356479515601089014103913905758167781274722185480533032632864783161565992137523200000000000000],
    [194245771198113770850041330074710139226950639049521135950706484858836434872846335103684734528043267452208691382438294874235576953221624627200000000000000],
    [13338220162791790410497612608943115148701788207202437034475271517313899917549148253387857872107928990094690333717512198456543014458206925619200000000000000],
    [], [], [], [], []]

def pTests : List PackedTest := [pTest1]
def pParts : List Part := [pPart1, pPart2, pPart3, pPart4, pPart5, pPart6, pPart7, pPart8, pPart9, pPart10, pPart11,
    pPart12, pPart13, pPart14, pPart15, pPart16, pPart17]

theorem pCovers : covers pParts pTests := by
  unfold covers
  rfl

def qTests : List PackedTest := [qTest1, qTest2]
def qParts : List Part := [qPart1, qPart2]

theorem qCovers : covers qParts qTests := by
  unfold covers
  rfl

def sTests : List PackedTest := [sTest1, sTest2, sTest3, sTest4, sTest5]
def sParts : List Part := [sPart1, sPart2, sPart3, sPart4, sPart5, sPart6, sPart7, sPart8, sPart9, sPart10, sPart11,
    sPart12, sPart13, sPart14, sPart15, sPart16, sPart17, sPart18, sPart19, sPart20, sPart21,
    sPart22, sPart23, sPart24, sPart25, sPart26, sPart27, sPart28, sPart29, sPart30, sPart31,
    sPart32, sPart33, sPart34, sPart35, sPart36, sPart37, sPart38, sPart39, sPart40, sPart41,
    sPart42, sPart43, sPart44, sPart45, sPart46, sPart47, sPart48, sPart49, sPart50, sPart51,
    sPart52, sPart53, sPart54, sPart55, sPart56, sPart57, sPart58, sPart59, sPart60, sPart61,
    sPart62, sPart63, sPart64, sPart65, sPart66, sPart67, sPart68, sPart69, sPart70, sPart71,
    sPart72, sPart73, sPart74, sPart75, sPart76, sPart77, sPart78, sPart79, sPart80, sPart81,
    sPart82, sPart83, sPart84, sPart85, sPart86, sPart87, sPart88, sPart89, sPart90, sPart91,
    sPart92, sPart93, sPart94]

theorem sCovers : covers sParts sTests := by
  unfold covers
  rfl

def qEmpty : List EmptyPart := [qEmpty1, qEmpty2, qEmpty3]

def sEmpty : List EmptyPart := []

theorem weightsValid : multipliers weights = true := by decide +kernel

theorem small : ((grid 9 9 9).all fun t => (gapTerm ratioU ratioV weights t).length.ble 1) = true := by
  decide +kernel

theorem total : agrees (partSum (2^1015) pParts + partSum (2^1015) qParts + partSum (2^1015) sParts + (emptySum (2^1015) qEmpty + emptySum (2^1015) sEmpty))
    (gapArray 1 classes ratioU ratioV weights) = true := by
  decide +kernel

open B26.Color in
theorem bound {n : ℕ} {P Q S : Poly Three} {F : ℝ} (h : Feasible 9 9 (4+0*n) P Q S F) :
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
      exact ⟨sTest1Valid, sTest2Valid, sTest3Valid, sTest4Valid, sTest5Valid⟩)
    pCovers qCovers sCovers
    (by
      simp only [pParts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
        and_true]
      exact ⟨pPart1Checked, pPart2Checked, pPart3Checked, pPart4Checked, pPart5Checked, pPart6Checked,
    pPart7Checked, pPart8Checked, pPart9Checked, pPart10Checked, pPart11Checked, pPart12Checked,
    pPart13Checked, pPart14Checked, pPart15Checked, pPart16Checked, pPart17Checked⟩)
    (by
      simp only [qParts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
        and_true]
      exact ⟨qPart1Checked, qPart2Checked⟩)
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
    sPart49Checked, sPart50Checked, sPart51Checked, sPart52Checked, sPart53Checked, sPart54Checked,
    sPart55Checked, sPart56Checked, sPart57Checked, sPart58Checked, sPart59Checked, sPart60Checked,
    sPart61Checked, sPart62Checked, sPart63Checked, sPart64Checked, sPart65Checked, sPart66Checked,
    sPart67Checked, sPart68Checked, sPart69Checked, sPart70Checked, sPart71Checked, sPart72Checked,
    sPart73Checked, sPart74Checked, sPart75Checked, sPart76Checked, sPart77Checked, sPart78Checked,
    sPart79Checked, sPart80Checked, sPart81Checked, sPart82Checked, sPart83Checked, sPart84Checked,
    sPart85Checked, sPart86Checked, sPart87Checked, sPart88Checked, sPart89Checked, sPart90Checked,
    sPart91Checked, sPart92Checked, sPart93Checked, sPart94Checked⟩)
    (by
      simp only [qEmpty, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
        and_true]
      exact ⟨qEmpty1Checked, qEmpty2Checked, qEmpty3Checked⟩)
    (by simp [sEmpty])
    weightsValid small total

end B26.Color.NineNineFour
