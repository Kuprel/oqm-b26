import Restriction
import Density

/-! A bound in more orbitals implies the same bound in fewer: extend each form by zero. -/
namespace B26.Fock
open Finset
noncomputable section
variable {ι ι' : Type*} [LinearOrder ι] [LinearOrder ι']

def extend (e : ι ↪o ι') (x : State ι) : State ι' :=
  Function.extend (Finset.map e.toEmbedding) x (fun _ => (0:ℂ))

lemma extend_map (e : ι ↪o ι') (x : State ι) (s : Finset ι) :
    extend e x (s.map e.toEmbedding) = x s :=
  (Finset.map_injective e.toEmbedding).extend_apply x _ s

lemma extend_zero (e : ι ↪o ι') (x : State ι) {t : Finset ι'}
    (h : ¬∃ s : Finset ι, s.map e.toEmbedding = t) : extend e x t = 0 :=
  Function.extend_apply' x _ t h

lemma extend_deg {p : ℕ} {x : State ι} (hx : Degree p x) (e : ι ↪o ι') :
    Degree p (extend e x) := by
  intro t ht
  by_cases h : ∃ s : Finset ι, s.map e.toEmbedding = t
  · obtain ⟨s,rfl⟩ := h
    rw [extend_map,hx s (by rwa [card_map] at ht)]
  · exact extend_zero e x h

lemma sign_map (e : ι ↪o ι') (a b : Finset ι) :
    sign (a.map e.toEmbedding) (b.map e.toEmbedding) = sign a b := by
  rw [sign,prod_map,sign]
  refine prod_congr rfl fun i _ => ?_
  rw [phase,filter_map,card_map,phase]
  congr 3
  ext j; simp

lemma extend_wedge (e : ι ↪o ι') (x y : State ι) :
    wedge (extend e x) (extend e y) = extend e (wedge x y) := by
  funext t
  by_cases h : ∃ s : Finset ι, s.map e.toEmbedding = t
  · obtain ⟨s,rfl⟩ := h
    rw [extend_map,wedge,embed_powerset,sum_map,wedge]
    refine sum_congr rfl fun a _ => ?_
    change sign (a.map e.toEmbedding) (s.map e.toEmbedding \ a.map e.toEmbedding) *
      extend e x (a.map e.toEmbedding) *
      extend e y (s.map e.toEmbedding \ a.map e.toEmbedding) = _
    rw [← map_sdiff,sign_map,extend_map,extend_map]
  · rw [extend_zero e _ h]
    refine sum_eq_zero fun a ha => ?_
    by_cases h1 : ∃ s : Finset ι, s.map e.toEmbedding = a
    · by_cases h2 : ∃ s : Finset ι, s.map e.toEmbedding = t \ a
      · obtain ⟨s1,e1⟩ := h1
        obtain ⟨s2,e2⟩ := h2
        exact absurd ⟨s1 ∪ s2,by
          rw [map_union,e1,e2,union_sdiff_of_subset (mem_powerset.mp ha)]⟩ h
      · rw [extend_zero e y h2,mul_zero]
    · rw [extend_zero e x h1,mul_zero,zero_mul]

variable [Fintype ι] [Fintype ι']

lemma extend_sq (e : ι ↪o ι') (x : State ι) : sq (extend e x) = sq x := by
  rw [sq_eq,sq_eq]
  have h : ∑ s, ‖x s‖^2 = ∑ t ∈ univ.map (mapEmbedding e.toEmbedding).toEmbedding,
      ‖extend e x t‖^2 := by
    rw [sum_map]
    refine sum_congr rfl fun s _ => ?_
    change ‖x s‖^2 = ‖extend e x (s.map e.toEmbedding)‖^2
    rw [extend_map]
  rw [h]
  symm
  refine sum_subset (subset_univ _) fun t _ ht => ?_
  rw [extend_zero e x (by
    rintro ⟨s,rfl⟩
    exact ht (mem_map.mpr ⟨s,mem_univ _,rfl⟩))]
  simp

theorem Bound.restrict {p q : ℕ} {B : ℝ} (h : Bound ι' p q B) (e : ι ↪o ι') :
    Bound ι p q B := by
  intro x y hx hy
  have := h _ _ (extend_deg hx e) (extend_deg hy e)
  rwa [extend_wedge,extend_sq,extend_sq,extend_sq] at this

end
end B26.Fock
