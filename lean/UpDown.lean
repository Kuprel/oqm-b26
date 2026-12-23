import QuarterTurn
import ColorStationary

/-!
An even number of orbitals split into pairs `up k`, `down k`, with every `up` before every
`down`. Exterior products factor through the two halves up to one shuffle sign.
-/
namespace B26.Fock
open Finset
open scoped ComplexConjugate
noncomputable section

structure UpDown (κ ι : Type*) [LinearOrder κ] [LinearOrder ι] where
  up : κ ↪o ι
  down : κ ↪o ι
  lt : ∀ i j, up i < down j
  cover : ∀ x, (∃ i, up i = x) ∨ ∃ i, down i = x

namespace UpDown
variable {κ ι : Type*} [LinearOrder κ] [LinearOrder ι]
variable (U : UpDown κ ι)

lemma ne (i j : κ) : U.up i ≠ U.down j := (U.lt i j).ne

def join (A B : Finset κ) : Finset ι := A.map U.up.toEmbedding ∪ B.map U.down.toEmbedding

@[simp] lemma up_mem {k : κ} {A B : Finset κ} : U.up k ∈ U.join A B ↔ k ∈ A := by
  simp [join,(U.ne _ _).symm]

@[simp] lemma down_mem {k : κ} {A B : Finset κ} : U.down k ∈ U.join A B ↔ k ∈ B := by
  simp [join,U.ne]

lemma ext_iff' {s t : Finset ι} :
    s = t ↔ (∀ k, U.up k ∈ s ↔ U.up k ∈ t) ∧ ∀ k, U.down k ∈ s ↔ U.down k ∈ t := by
  constructor
  · rintro rfl; simp
  · rintro ⟨h1,h2⟩
    ext x
    rcases U.cover x with ⟨k,rfl⟩|⟨k,rfl⟩
    · exact h1 k
    · exact h2 k

lemma disj (A B : Finset κ) :
    Disjoint (A.map U.up.toEmbedding) (B.map U.down.toEmbedding) := by
  rw [disjoint_left]
  intro x hx hy
  obtain ⟨i,_,rfl⟩ := mem_map.mp hx
  obtain ⟨j,_,h⟩ := mem_map.mp hy
  exact U.ne i j h.symm

@[simp] lemma card_join (A B : Finset κ) : (U.join A B).card = A.card + B.card := by
  rw [join,card_union_of_disjoint (U.disj A B),card_map,card_map]

lemma join_union (A B A' B' : Finset κ) : U.join A B ∪ U.join A' B' = U.join (A∪A') (B∪B') := by
  rw [U.ext_iff']; simp

lemma join_sdiff (A B A' B' : Finset κ) : U.join A B \ U.join A' B' = U.join (A\A') (B\B') := by
  rw [U.ext_iff']; simp

lemma join_disjoint (A B A' B' : Finset κ) :
    Disjoint (U.join A B) (U.join A' B') ↔ Disjoint A A' ∧ Disjoint B B' := by
  simp only [disjoint_left]
  constructor
  · intro h
    exact ⟨fun k h1 h2 => h (U.up_mem.mpr h1) (U.up_mem.mpr h2),
      fun k h1 h2 => h (U.down_mem.mpr h1) (U.down_mem.mpr h2)⟩
  · rintro ⟨h1,h2⟩ x hx hy
    rcases U.cover x with ⟨k,rfl⟩|⟨k,rfl⟩
    · exact h1 (U.up_mem.mp hx) (U.up_mem.mp hy)
    · exact h2 (U.down_mem.mp hx) (U.down_mem.mp hy)

lemma phase_up (k : κ) (A B : Finset κ) : phase (U.up k) (U.join A B) = phase k A := by
  unfold phase
  congr 1
  have : (U.join A B).filter (· < U.up k) = (A.filter (· < k)).map U.up.toEmbedding := by
    rw [U.ext_iff']
    simp [U.ne,(U.lt _ _).not_gt]
  rw [this,card_map]

lemma phase_down (k : κ) (A B : Finset κ) :
    phase (U.down k) (U.join A B) = (-1:ℂ)^A.card * phase k B := by
  unfold phase
  rw [← pow_add]
  congr 1
  have : (U.join A B).filter (· < U.down k) = U.join A (B.filter (· < k)) := by
    rw [U.ext_iff']
    simp [U.lt]
  rw [this,card_join]

lemma sign_join (A B A' B' : Finset κ) :
    sign (U.join A B) (U.join A' B') = sign A A' * sign B B' * (-1:ℂ)^(A'.card * B.card) := by
  unfold sign
  conv_lhs => rw [join]
  rw [prod_union (U.disj A B),prod_map,prod_map]
  simp only [RelEmbedding.coe_toEmbedding,phase_up,phase_down,prod_mul_distrib,prod_const,pow_mul]
  ring

variable [Fintype κ] [Fintype ι]

/-- Subsets of the orbitals are pairs of subsets of the sites. -/
def parts : Finset κ × Finset κ ≃ Finset ι where
  toFun p := U.join p.1 p.2
  invFun s := (univ.filter (U.up · ∈ s),univ.filter (U.down · ∈ s))
  left_inv p := by ext <;> simp
  right_inv s := by rw [U.ext_iff']; simp

lemma sum_join {M : Type*} [AddCommMonoid M] (F : Finset ι → M) :
    ∑ s, F s = ∑ A, ∑ B, F (U.join A B) := by
  rw [← U.parts.sum_comp,Fintype.sum_prod_type]; rfl

lemma join_univ : U.join univ univ = univ := by rw [U.ext_iff']; simp

include U in
lemma card_eq : Fintype.card ι = 2 * Fintype.card κ := by
  rw [← card_univ,← U.join_univ,card_join,card_univ]; ring

lemma sq_join (x : State ι) : sq x = ∑ A, ∑ B, ‖x (U.join A B)‖^2 := by
  rw [sq_eq,U.sum_join]

end UpDown

/-- Any linearly ordered set of even size can be split in this way. -/
theorem exists_upDown {ι : Type*} [LinearOrder ι] [Fintype ι] {m : ℕ}
    (h : Fintype.card ι = 2*m) : Nonempty (UpDown (Fin m) ι) := by
  let e : Fin (m+m) ≃o ι := Fintype.orderIsoFinOfCardEq ι (by omega)
  refine ⟨⟨(Fin.castAddOrderEmb m).trans e.toOrderEmbedding,
    (Fin.natAddOrderEmb m).trans e.toOrderEmbedding,?_,?_⟩⟩
  · intro i j
    apply e.lt_iff_lt.mpr
    change (i:ℕ) < m + j
    omega
  · intro x
    obtain ⟨y,rfl⟩ := e.surjective x
    induction y using Fin.addCases with
    | left i => exact Or.inl ⟨i,rfl⟩
    | right i => exact Or.inr ⟨i,rfl⟩

end
end B26.Fock
