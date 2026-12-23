import CoupledZWeight
import ParityCertificate
import CoupledZTestQ1Valid
import CoupledZTestQ2Valid
import CoupledZPartQ1
import CoupledZTestS1Valid
import CoupledZTestS2Valid
import CoupledZPartS1

/-!
# Joining the parts
-/

namespace B26.Color.CoupledZ
open Packed

set_option maxRecDepth 65536
set_option maxHeartbeats 80000000

def qTests : List PackedTest := [qTest1, qTest2]
def qParts : List Part := [qPart1]

theorem qCovers : covers qParts qTests := by
  unfold covers
  rfl

def sTests : List PackedTest := [sTest1, sTest2]
def sParts : List Part := [sPart1]

theorem sCovers : covers sParts sTests := by
  unfold covers
  rfl

theorem total : agrees (0 + partSum (2^1015) qParts + -partSum (2^1015) sParts)
    (weightArray classes weight) = true := by
  decide +kernel

lemma fits {P Q S : Poly Three} (h : Shape 5 4 13 P Q S) : classes.Fits 5 4 P :=
  Classes.fits_odd classesValid h (by decide)

theorem weight_nonneg {P Q S : Poly Three} (h : Shape 5 4 13 P Q S) :
    0 ≤ ∑ t ∈ (grid 5 5 4).toFinset, (weight t : ℝ) * realCoeff P t :=
  (fits h).nonneg
    ⟨0, le_rfl, zero_rep _⟩
    ((fits h).second_parts (B := 2^1015) (L := 5) (E := 8) h (by decide) (by decide)
    (by
      simp only [qTests, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
        and_true]
      exact ⟨qTest1Valid, qTest2Valid⟩) qCovers
    (by
      simp only [qParts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
        and_true]
      exact qPart1Checked))
    ((fits h).third_parts_neg (B := 2^1015) (L := 5) (E := 8) h (by decide) (by decide) (by decide)
    (by
      simp only [sTests, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
        and_true]
      exact ⟨sTest1Valid, sTest2Valid⟩) sCovers
    (by
      simp only [sParts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
        and_true]
      exact sPart1Checked))
    total

end B26.Color.CoupledZ
