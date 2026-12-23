import NineSevenClasses
import EmptyCorner
import NineSevenSixTestP1Valid
import NineSevenSixPartP1
import NineSevenSixPartP2
import NineSevenSixTestQ1Valid
import NineSevenSixTestQ2Valid
import NineSevenSixTestQ3Valid
import NineSevenSixPartQ1
import NineSevenSixTestS1Valid
import NineSevenSixTestS2Valid
import NineSevenSixTestS3Valid
import NineSevenSixTestS4Valid
import NineSevenSixTestS5Valid
import NineSevenSixTestS6Valid
import NineSevenSixPartS1
import NineSevenSixPartS2
import NineSevenSixPartS3
import NineSevenSixPartS4
import NineSevenSixPartS5
import NineSevenSixPartS6
import NineSevenSixPartS7
import NineSevenSixPartS8
import NineSevenSixPartS9
import NineSevenSixPartS10
import NineSevenSixPartS11
import NineSevenSixPartS12
import NineSevenSixPartS13
import NineSevenSixPartS14
import NineSevenSixPartS15
import NineSevenSixPartS16
import NineSevenSixPartS17
import NineSevenSixPartS18
import NineSevenSixPartS19
import NineSevenSixPartS20
import NineSevenSixEmptyQ1

/-!
# Joining the parts
-/

namespace B26.Color.NineSevenSix

open NineSeven

set_option maxRecDepth 65536
set_option maxHeartbeats 80000000

def ratioU : Coef := [35]
def ratioV : Coef := [6]
def weights : List Coef :=
    
    [[10645080983609416195269264087446248828711170301834690651820902006783900921976612290293543967400835644806758528613100879494041841787748244563711224315299570141253241951058431152835114137812992000000000],
    [932834266678493306294615363515309822675726665872740638528100095024410573506511402646384395162705433967501930228749153202456526303421333065379920108423532897233939843098510253345564786688000000000],
    [412431847145250075116275888153445978054756109655665251332107896279577224493041323767487208921735550992952090988239417262921951647763145518057151167791012755637103460134693751391520901038080000000000],
    [132273017578614533539087157417944326953332381678061644506813944193659793447466992151546588463211835568539373993920861296932457304629971565795231009494730163571346436623059505967269937152000000000],
    [114485998819303211688175653953079248226776577733069776763581718962279958380852316924614897796751891264077627867921232709688785899947430039307346275394592201702869601322809859270183921647616000000000],
    [], [], [], [], []]

def pTests : List PackedTest := [pTest1]
def pParts : List Part := [pPart1, pPart2]

theorem pCovers : covers pParts pTests := by
  unfold covers
  rfl

def qTests : List PackedTest := [qTest1, qTest2, qTest3]
def qParts : List Part := [qPart1]

theorem qCovers : covers qParts qTests := by
  unfold covers
  rfl

def sTests : List PackedTest := [sTest1, sTest2, sTest3, sTest4, sTest5, sTest6]
def sParts : List Part := [sPart1, sPart2, sPart3, sPart4, sPart5, sPart6, sPart7, sPart8, sPart9, sPart10, sPart11,
    sPart12, sPart13, sPart14, sPart15, sPart16, sPart17, sPart18, sPart19, sPart20]

theorem sCovers : covers sParts sTests := by
  unfold covers
  rfl

def qEmpty : List EmptyPart := [qEmpty1]

def sEmpty : List EmptyPart := []

theorem weightsValid : multipliers weights = true := by decide +kernel

theorem small : ((grid 9 9 7).all fun t => (gapTerm ratioU ratioV weights t).length.ble 1) = true := by
  decide +kernel

theorem total : agrees (partSum (2^1015) pParts + partSum (2^1015) qParts + partSum (2^1015) sParts + (emptySum (2^1015) qEmpty + emptySum (2^1015) sEmpty))
    (gapArray 1 classes ratioU ratioV weights) = true := by
  decide +kernel

open B26.Color in
theorem bound {n : ℕ} {P Q S : Poly Three} {F : ℝ} (h : Feasible 9 7 (6+0*n) P Q S F) :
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
      exact ⟨qTest1Valid, qTest2Valid, qTest3Valid⟩)
    (by
      simp only [sTests, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
        and_true]
      exact ⟨sTest1Valid, sTest2Valid, sTest3Valid, sTest4Valid, sTest5Valid, sTest6Valid⟩)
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
      exact qEmpty1Checked)
    (by simp [sEmpty])
    weightsValid small total

end B26.Color.NineSevenSix
