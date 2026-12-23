import SevenSevenClasses
import EmptyCorner
import SevenSevenSixTestP1Valid
import SevenSevenSixPartP1
import SevenSevenSixTestQ1Valid
import SevenSevenSixTestQ2Valid
import SevenSevenSixTestQ3Valid
import SevenSevenSixPartQ1
import SevenSevenSixTestS1Valid
import SevenSevenSixTestS2Valid
import SevenSevenSixTestS3Valid
import SevenSevenSixTestS4Valid
import SevenSevenSixPartS1
import SevenSevenSixPartS2
import SevenSevenSixPartS3
import SevenSevenSixPartS4
import SevenSevenSixPartS5
import SevenSevenSixPartS6
import SevenSevenSixPartS7
import SevenSevenSixPartS8
import SevenSevenSixPartS9

/-!
# Joining the parts
-/

namespace B26.Color.SevenSevenSix

open SevenSeven

set_option maxRecDepth 65536
set_option maxHeartbeats 80000000

def ratioU : Coef := [100]
def ratioV : Coef := [21]
def weights : List Coef :=
    [[678443189231542290264150821342528043545973816948944894951424000000],
    [245594508765625497307249834362243667187310069042864979968000000],
    [98813618839789652113060663349064079851027487728855681073152000000],
    [15561657424941594716214205931329088608532210952113976508416000000], [], [], [], []]

def pTests : List PackedTest := [pTest1]
def pParts : List Part := [pPart1]

theorem pCovers : covers pParts pTests := by
  unfold covers
  rfl

def qTests : List PackedTest := [qTest1, qTest2, qTest3]
def qParts : List Part := [qPart1]

theorem qCovers : covers qParts qTests := by
  unfold covers
  rfl

def sTests : List PackedTest := [sTest1, sTest2, sTest3, sTest4]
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
theorem bound {n : ℕ} {P Q S : Poly Three} {F : ℝ} (h : Feasible 7 7 (6+0*n) P Q S F) :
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
      exact ⟨qTest1Valid, qTest2Valid, qTest3Valid⟩)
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
    sPart7Checked, sPart8Checked, sPart9Checked⟩)
    (by simp [qEmpty])
    (by simp [sEmpty])
    weightsValid small total

end B26.Color.SevenSevenSix
