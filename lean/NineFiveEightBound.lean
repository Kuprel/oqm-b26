import NineFiveClasses
import EmptyCorner
import NineFiveEightTestP1Valid
import NineFiveEightPartP1
import NineFiveEightTestQ1Valid
import NineFiveEightPartQ1
import NineFiveEightTestS1Valid
import NineFiveEightTestS2Valid
import NineFiveEightTestS3Valid
import NineFiveEightTestS4Valid
import NineFiveEightPartS1
import NineFiveEightPartS2
import NineFiveEightPartS3
import NineFiveEightPartS4
import NineFiveEightPartS5
import NineFiveEightPartS6
import NineFiveEightPartS7
import NineFiveEightPartS8
import NineFiveEightPartS9
import NineFiveEightPartS10

/-!
# Joining the parts
-/

namespace B26.Color.NineFiveEight

open NineFive

set_option maxRecDepth 65536
set_option maxHeartbeats 80000000

def ratioU : Coef := [5]
def ratioV : Coef := [1]
def weights : List Coef :=
    
    [[20077580329703004143658147735539560318308927443544587292171864040165408175359035631152168331740082607636167223944109516390400000000],
    [317111317256013343702410714284690807220933283448008806128869049120564188031288721737247030100904516272440048249737733734400000000],
    [1253113669473310112120677695483059341194214798460005503759356591234318794883402061873961531242247797668568354787644407808000000000],
    [489125346753210530827964116981337496194340523810794710007067658898962916182343120916745869577215719601137541340725248000000000],
    [255348162952857559141334011208437185066436010879705585620646994623241766820739919663699453115706967094016829253935599452160000000],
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

def sTests : List PackedTest := [sTest1, sTest2, sTest3, sTest4]
def sParts : List Part := [sPart1, sPart2, sPart3, sPart4, sPart5, sPart6, sPart7, sPart8, sPart9, sPart10]

theorem sCovers : covers sParts sTests := by
  unfold covers
  rfl

def qEmpty : List EmptyPart := []

def sEmpty : List EmptyPart := []

theorem weightsValid : multipliers weights = true := by decide +kernel

theorem small : ((grid 9 9 5).all fun t => (gapTerm ratioU ratioV weights t).length.ble 1) = true := by
  decide +kernel

theorem total : agrees (partSum (2^1015) pParts + partSum (2^1015) qParts + partSum (2^1015) sParts + (emptySum (2^1015) qEmpty + emptySum (2^1015) sEmpty))
    (gapArray 1 classes ratioU ratioV weights) = true := by
  decide +kernel

open B26.Color in
theorem bound {n : ℕ} {P Q S : Poly Three} {F : ℝ} (h : Feasible 9 5 (8+0*n) P Q S F) :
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
      exact pPart1Checked)
    (by
      simp only [qParts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
        and_true]
      exact qPart1Checked)
    (by
      simp only [sParts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
        and_true]
      exact ⟨sPart1Checked, sPart2Checked, sPart3Checked, sPart4Checked, sPart5Checked, sPart6Checked,
    sPart7Checked, sPart8Checked, sPart9Checked, sPart10Checked⟩)
    (by simp [qEmpty])
    (by simp [sEmpty])
    weightsValid small total

end B26.Color.NineFiveEight
