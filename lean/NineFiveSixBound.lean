import NineFiveClasses
import EmptyCorner
import NineFiveSixTestP1Valid
import NineFiveSixPartP1
import NineFiveSixTestQ1Valid
import NineFiveSixPartQ1
import NineFiveSixTestS1Valid
import NineFiveSixTestS2Valid
import NineFiveSixTestS3Valid
import NineFiveSixTestS4Valid
import NineFiveSixTestS5Valid
import NineFiveSixPartS1
import NineFiveSixPartS2
import NineFiveSixPartS3
import NineFiveSixPartS4
import NineFiveSixPartS5
import NineFiveSixPartS6
import NineFiveSixPartS7
import NineFiveSixPartS8
import NineFiveSixPartS9
import NineFiveSixPartS10
import NineFiveSixPartS11
import NineFiveSixPartS12
import NineFiveSixEmptyQ1

/-!
# Joining the parts
-/

namespace B26.Color.NineFiveSix

open NineFive

set_option maxRecDepth 65536
set_option maxHeartbeats 80000000

def ratioU : Coef := [25]
def ratioV : Coef := [6]
def weights : List Coef :=
    
    [[370003190945179448269345302377482758434616390150166942948211069943740053643547278642660351268065246372428313954807999102976000000],
    [125147349217635025505549446961573293076128047060937461733739738198616895156558310040165984278468681538265740753726603264000000],
    [16615771379243340424039802054250514521914858169176339943574870333998209142977387077694295618717215728589830519321899565056000000],
    [67438669244862180818219225302676744188074653772752044796999819323787975171542540179949881825874911033047739242762993664000000],
    [4275856195144384537192620124762297213061802810711165601389320355891229310749528138459088678220686233451993987434577657856000000],
    [], [], [], [], []]

def pTests : List PackedTest := [pTest1]
def pParts : List Part := [pPart1]

theorem pCovers : covers pParts pTests := by
  unfold covers
  rfl

def qTests : List PackedTest := [qTest1]
def qParts : List Part := [qPart1]

theorem qCovers : covers qParts qTests := by
  unfold covers
  rfl

def sTests : List PackedTest := [sTest1, sTest2, sTest3, sTest4, sTest5]
def sParts : List Part := [sPart1, sPart2, sPart3, sPart4, sPart5, sPart6, sPart7, sPart8, sPart9, sPart10, sPart11,
    sPart12]

theorem sCovers : covers sParts sTests := by
  unfold covers
  rfl

def qEmpty : List EmptyPart := [qEmpty1]

def sEmpty : List EmptyPart := []

theorem weightsValid : multipliers weights = true := by decide +kernel

theorem small : ((grid 9 9 5).all fun t => (gapTerm ratioU ratioV weights t).length.ble 1) = true := by
  decide +kernel

theorem total : agrees (partSum (2^1015) pParts + partSum (2^1015) qParts + partSum (2^1015) sParts + (emptySum (2^1015) qEmpty + emptySum (2^1015) sEmpty))
    (gapArray 1 classes ratioU ratioV weights) = true := by
  decide +kernel

open B26.Color in
theorem bound {n : ℕ} {P Q S : Poly Three} {F : ℝ} (h : Feasible 9 5 (6+0*n) P Q S F) :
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
    sPart7Checked, sPart8Checked, sPart9Checked, sPart10Checked, sPart11Checked, sPart12Checked⟩)
    (by
      simp only [qEmpty, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
        and_true]
      exact qEmpty1Checked)
    (by simp [sEmpty])
    weightsValid small total

end B26.Color.NineFiveSix
