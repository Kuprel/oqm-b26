import CoupledXWeight
import ParityCertificate
import CoupledXTestP1Valid
import CoupledXTestP2Valid
import CoupledXPartP1
import CoupledXPartP2
import CoupledXPartP3
import CoupledXTestQ1Valid
import CoupledXPartQ1
import CoupledXTestS1Valid
import CoupledXPartS1
import CoupledXPartS2
import CoupledXPartS3
import CoupledXPartS4
import CoupledXPartS5
import CoupledXPartS6
import CoupledXPartS7
import CoupledXPartS8
import CoupledXPartS9
import CoupledXPartS10
import CoupledXPartS11
import CoupledXPartS12
import CoupledXPartS13
import CoupledXPartS14
import CoupledXPartS15
import CoupledXPartS16
import CoupledXPartS17
import CoupledXPartS18
import CoupledXPartS19

/-!
# Joining the parts
-/

namespace B26.Color.CoupledX
open Packed

set_option maxRecDepth 65536
set_option maxHeartbeats 80000000

def pTests : List PackedTest := [pTest1, pTest2]
def pParts : List Part := [pPart1, pPart2, pPart3]

theorem pCovers : covers pParts pTests := by
  unfold covers
  rfl

def qTests : List PackedTest := [qTest1]
def qParts : List Part := [qPart1]

theorem qCovers : covers qParts qTests := by
  unfold covers
  rfl

def sTests : List PackedTest := [sTest1]
def sParts : List Part := [sPart1, sPart2, sPart3, sPart4, sPart5, sPart6, sPart7, sPart8, sPart9, sPart10, sPart11,
     sPart12, sPart13, sPart14, sPart15, sPart16, sPart17, sPart18, sPart19]

theorem sCovers : covers sParts sTests := by
  unfold covers
  rfl

theorem total : agrees (partSum (2^1015) pParts + partSum (2^1015) qParts + partSum (2^1015) sParts)
    (weightArray classes weight) = true := by
  decide +kernel

lemma fits {P Q S : Poly Three} (h : Shape 5 9 8 P Q S) : classes.Fits 5 9 P :=
  Classes.fits_odd classesValid h (by decide)

theorem weight_nonneg {P Q S : Poly Three} (h : Shape 5 9 8 P Q S) :
    0 ≤ ∑ t ∈ (grid 5 5 9).toFinset, (weight t : ℝ) * realCoeff P t :=
  (fits h).nonneg
    ((fits h).first_parts (B := 2^1015) h
    (by
      simp only [pTests, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
        and_true]
      exact ⟨pTest1Valid, pTest2Valid⟩) pCovers
    (by
      simp only [pParts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
        and_true]
      exact ⟨pPart1Checked, pPart2Checked, pPart3Checked⟩))
    ((fits h).second_parts (B := 2^1015) (L := 10) (E := 3) h (by decide) (by decide)
    (by
      simp only [qTests, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
        and_true]
      exact qTest1Valid) qCovers
    (by
      simp only [qParts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
        and_true]
      exact qPart1Checked))
    ((fits h).third_parts (B := 2^1015) (L := 10) (E := 3) h (by decide) (by decide) (by decide)
    (by
      simp only [sTests, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
        and_true]
      exact sTest1Valid) sCovers
    (by
      simp only [sParts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
        and_true]
      exact ⟨sPart1Checked, sPart2Checked, sPart3Checked, sPart4Checked, sPart5Checked, sPart6Checked,
     sPart7Checked, sPart8Checked, sPart9Checked, sPart10Checked, sPart11Checked, sPart12Checked,
     sPart13Checked, sPart14Checked, sPart15Checked, sPart16Checked, sPart17Checked, sPart18Checked,
     sPart19Checked⟩))
    total

end B26.Color.CoupledX
