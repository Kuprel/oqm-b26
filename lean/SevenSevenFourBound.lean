import SevenSevenClasses
import EmptyCorner
import SevenSevenFourTestP1Valid
import SevenSevenFourPartP1
import SevenSevenFourTestQ1Valid
import SevenSevenFourTestQ2Valid
import SevenSevenFourPartQ1
import SevenSevenFourTestS1Valid
import SevenSevenFourTestS2Valid
import SevenSevenFourTestS3Valid
import SevenSevenFourTestS4Valid
import SevenSevenFourTestS5Valid
import SevenSevenFourPartS1
import SevenSevenFourPartS2
import SevenSevenFourPartS3
import SevenSevenFourPartS4
import SevenSevenFourPartS5
import SevenSevenFourPartS6
import SevenSevenFourPartS7
import SevenSevenFourPartS8
import SevenSevenFourPartS9
import SevenSevenFourEmptyQ1

/-!
# Joining the parts
-/

namespace B26.Color.SevenSevenFour

open SevenSeven

set_option maxRecDepth 65536
set_option maxHeartbeats 80000000

def ratioU : Coef := [25]
def ratioV : Coef := [7]
def weights : List Coef :=
    
    [[30011646073189714458517633114030195214148360603159911217669184617060044659632445823385600000000],
    [1627102478667495395107942512467813601299093834173023275490464967462536602867413811200000000],
    [3576947894202967445392236137946345172702128335147644828937295002534169123804126117888000000000],
    [237631932256696405589034257037699692139365310731763435541661257459862491597852114944000000000],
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

def qEmpty : List EmptyPart := [qEmpty1]

def sEmpty : List EmptyPart := []

theorem weightsValid : multipliers weights = true := by decide +kernel

theorem small : ((grid 7 7 7).all fun t => (gapTerm ratioU ratioV weights t).length.ble 1) = true := by
  decide +kernel

theorem total : agrees (partSum (2^1015) pParts + partSum (2^1015) qParts + partSum (2^1015) sParts + (emptySum (2^1015) qEmpty + emptySum (2^1015) sEmpty))
    (gapArray 1 classes ratioU ratioV weights) = true := by
  decide +kernel

open B26.Color in
theorem bound {n : ℕ} {P Q S : Poly Three} {F : ℝ} (h : Feasible 7 7 (4+0*n) P Q S F) :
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
    (by
      simp only [qEmpty, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
        and_true]
      exact qEmpty1Checked)
    (by simp [sEmpty])
    weightsValid small total

end B26.Color.SevenSevenFour
