import ElevenFiveSixXWeight
import ParityCertificate
import ElevenFiveSixXTestP1Valid
import ElevenFiveSixXTestP2Valid
import ElevenFiveSixXTestP3Valid
import ElevenFiveSixXTestP4Valid
import ElevenFiveSixXPartP1
import ElevenFiveSixXPartP2
import ElevenFiveSixXPartP3
import ElevenFiveSixXTestQ1Valid
import ElevenFiveSixXTestQ2Valid
import ElevenFiveSixXPartQ1
import ElevenFiveSixXTestS1Valid
import ElevenFiveSixXTestS2Valid
import ElevenFiveSixXPartS1
import ElevenFiveSixXPartS2
import ElevenFiveSixXPartS3
import ElevenFiveSixXPartS4
import ElevenFiveSixXPartS5
import ElevenFiveSixXPartS6

/-!
# Joining the parts
-/

namespace B26.Color.ElevenFiveSixX
open Packed

set_option maxRecDepth 65536
set_option maxHeartbeats 80000000

def pTests : List PackedTest := [pTest1, pTest2, pTest3, pTest4]
def pParts : List Part := [pPart1, pPart2, pPart3]

theorem pCovers : covers pParts pTests := by
  unfold covers
  rfl

def qTests : List PackedTest := [qTest1, qTest2]
def qParts : List Part := [qPart1]

theorem qCovers : covers qParts qTests := by
  unfold covers
  rfl

def sTests : List PackedTest := [sTest1, sTest2]
def sParts : List Part := [sPart1, sPart2, sPart3, sPart4, sPart5, sPart6]

theorem sCovers : covers sParts sTests := by
  unfold covers
  rfl

theorem total : agrees (partSum (2^1015) pParts + partSum (2^1015) qParts + partSum (2^1015) sParts)
    (weightArray classes weight) = true := by
  decide +kernel

lemma fits {P Q S : Poly Three} (h : Shape 5 11 6 P Q S) : classes.Fits 5 11 P :=
  Classes.fits_odd classesValid h (by decide)

theorem weight_nonneg {P Q S : Poly Three} (h : Shape 5 11 6 P Q S) :
    0 ≤ ∑ t ∈ (grid 5 5 11).toFinset, (weight t : ℝ) * realCoeff P t :=
  (fits h).nonneg
    ((fits h).first_parts (B := 2^1015) h
    (by
      simp only [pTests, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
        and_true]
      exact ⟨pTest1Valid, pTest2Valid, pTest3Valid, pTest4Valid⟩) pCovers
    (by
      simp only [pParts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
        and_true]
      exact ⟨pPart1Checked, pPart2Checked, pPart3Checked⟩))
    ((fits h).second_parts (B := 2^1015) (L := 11) (E := 1) h (by decide) (by decide)
    (by
      simp only [qTests, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
        and_true]
      exact ⟨qTest1Valid, qTest2Valid⟩) qCovers
    (by
      simp only [qParts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
        and_true]
      exact qPart1Checked))
    ((fits h).third_parts (B := 2^1015) (L := 11) (E := 1) h (by decide) (by decide) (by decide)
    (by
      simp only [sTests, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
        and_true]
      exact ⟨sTest1Valid, sTest2Valid⟩) sCovers
    (by
      simp only [sParts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
        and_true]
      exact ⟨sPart1Checked, sPart2Checked, sPart3Checked, sPart4Checked, sPart5Checked, sPart6Checked⟩))
    total

end B26.Color.ElevenFiveSixX
