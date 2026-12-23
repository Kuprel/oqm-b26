import ElevenFiveSixZWeight
import ParityCertificate
import ElevenFiveSixZTestP1Valid
import ElevenFiveSixZTestP2Valid
import ElevenFiveSixZTestP3Valid
import ElevenFiveSixZPartP1
import ElevenFiveSixZTestQ1Valid
import ElevenFiveSixZTestQ2Valid
import ElevenFiveSixZTestQ3Valid
import ElevenFiveSixZTestQ4Valid
import ElevenFiveSixZTestQ5Valid
import ElevenFiveSixZTestQ6Valid
import ElevenFiveSixZTestQ7Valid
import ElevenFiveSixZTestQ8Valid
import ElevenFiveSixZTestQ9Valid
import ElevenFiveSixZPartQ1
import ElevenFiveSixZTestS1Valid
import ElevenFiveSixZTestS2Valid
import ElevenFiveSixZTestS3Valid
import ElevenFiveSixZPartS1
import ElevenFiveSixZPartS2
import ElevenFiveSixZPartS3

/-!
# Joining the parts
-/

namespace B26.Color.ElevenFiveSixZ
open Packed

set_option maxRecDepth 65536
set_option maxHeartbeats 80000000

def pTests : List PackedTest := [pTest1, pTest2, pTest3]
def pParts : List Part := [pPart1]

theorem pCovers : covers pParts pTests := by
  unfold covers
  rfl

def qTests : List PackedTest := [qTest1, qTest2, qTest3, qTest4, qTest5, qTest6, qTest7, qTest8, qTest9]
def qParts : List Part := [qPart1]

theorem qCovers : covers qParts qTests := by
  unfold covers
  rfl

def sTests : List PackedTest := [sTest1, sTest2, sTest3]
def sParts : List Part := [sPart1, sPart2, sPart3]

theorem sCovers : covers sParts sTests := by
  unfold covers
  rfl

theorem total : agrees (partSum (2^1015) pParts + partSum (2^1015) qParts + -partSum (2^1015) sParts)
    (weightArray classes weight) = true := by
  decide +kernel

lemma fits {P Q S : Poly Three} (h : Shape 5 6 11 P Q S) : classes.Fits 5 6 P :=
  Classes.fits_odd classesValid h (by decide)

theorem weight_nonneg {P Q S : Poly Three} (h : Shape 5 6 11 P Q S) :
    0 ≤ ∑ t ∈ (grid 5 5 6).toFinset, (weight t : ℝ) * realCoeff P t :=
  (fits h).nonneg
    ((fits h).first_parts (B := 2^1015) h
    (by
      simp only [pTests, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
        and_true]
      exact ⟨pTest1Valid, pTest2Valid, pTest3Valid⟩) pCovers
    (by
      simp only [pParts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
        and_true]
      exact pPart1Checked))
    ((fits h).second_parts (B := 2^1015) (L := 6) (E := 6) h (by decide) (by decide)
    (by
      simp only [qTests, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
        and_true]
      exact ⟨qTest1Valid, qTest2Valid, qTest3Valid, qTest4Valid, qTest5Valid, qTest6Valid, qTest7Valid,
     qTest8Valid, qTest9Valid⟩) qCovers
    (by
      simp only [qParts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
        and_true]
      exact qPart1Checked))
    ((fits h).third_parts_neg (B := 2^1015) (L := 6) (E := 6) h (by decide) (by decide) (by decide)
    (by
      simp only [sTests, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
        and_true]
      exact ⟨sTest1Valid, sTest2Valid, sTest3Valid⟩) sCovers
    (by
      simp only [sParts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
        and_true]
      exact ⟨sPart1Checked, sPart2Checked, sPart3Checked⟩))
    total

end B26.Color.ElevenFiveSixZ
