import Partitions
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
Paired forms of mixed degree. Each weight counts the pairs carried by one of the three
forms, and one inequality for a single pair implies the bound for any number of pairs.
-/
namespace B26
open Finset
noncomputable section
variable {ι : Type*} [DecidableEq ι]

/-- The one-pair inequality with weights `a`, `b`, `c`. -/
def SiteBound (a b c : ℝ) : Prop := ∀ x u y v z w : ℝ,
  (a*x*v*w + b*u*y*w + c*u*v*z)^2 ≤ (x^2+u^2) * (y^2+v^2) * (z^2+w^2)

def graded (a : ℝ) (f : Finset ι → ℝ) (s : Finset ι) : ℝ := a^s.card * f s

lemma triple_scale (U : Finset ι) (f g h : Finset ι → ℝ) (a b c : ℝ) :
    triple U (fun s => a * f s) (fun s => b * g s) (fun s => c * h s) =
      a*b*c * triple U f g h := by
  simp only [triple,mul_sum]
  exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by ring

lemma triple_nn {U : Finset ι} {f g h : Finset ι → ℝ} (hf : ∀ s, 0 ≤ f s)
    (hg : ∀ s, 0 ≤ g s) (hh : ∀ s, 0 ≤ h s) : 0 ≤ triple U f g h :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (hf _) (hg _)) (hh _)

/-- Agreement on subsets of `U` is enough. -/
lemma triple_congr {U : Finset ι} {f f' g g' h h' : Finset ι → ℝ}
    (hf : ∀ s ⊆ U, f s = f' s) (hg : ∀ s ⊆ U, g s = g' s) (hh : ∀ s ⊆ U, h s = h' s) :
    triple U f g h = triple U f' g' h' := by
  refine sum_congr rfl fun s hs => sum_congr rfl fun t ht => ?_
  rw [hf s (mem_powerset.mp hs),hg t ((mem_powerset.mp ht).trans sdiff_subset),
    hh _ (sdiff_subset.trans sdiff_subset)]

theorem graded_bound {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : SiteBound a b c) (U : Finset ι) (f g h : Finset ι → ℝ)
    (hf : ∀ s, 0 ≤ f s) (hg : ∀ s, 0 ≤ g s) (hh : ∀ s, 0 ≤ h s) :
    triple U (graded a f) (graded b g) (graded c h) ≤
      √(energy U f) * √(energy U g) * √(energy U h) := by
  induction U using Finset.induction_on generalizing f g h with
  | empty =>
    simp [triple,energy,graded,Real.sqrt_sq (hf _),Real.sqrt_sq (hg _),Real.sqrt_sq (hh _)]
  | @insert i U hi ih =>
    have take (a : ℝ) (f : Finset ι → ℝ) (s : Finset ι) (hsU : s ⊆ U) :
        takeSite i (graded a f) s = a * graded a (takeSite i f) s := by
      rw [takeSite,graded,graded,card_insert_of_notMem (notMem_mono hsU hi),pow_succ,takeSite]
      ring
    have one (f : Finset ι → ℝ) (s : Finset ι) : f s = 1 * f s := (one_mul _).symm
    rw [triple_insert hi]
    have h1 : triple U (takeSite i (graded a f)) (graded b g) (graded c h) =
        a * triple U (graded a (takeSite i f)) (graded b g) (graded c h) := by
      rw [triple_congr (take a f) (fun s _ => one _ s) (fun s _ => one _ s),triple_scale]; ring
    have h2 : triple U (graded a f) (takeSite i (graded b g)) (graded c h) =
        b * triple U (graded a f) (graded b (takeSite i g)) (graded c h) := by
      rw [triple_congr (fun s _ => one _ s) (take b g) (fun s _ => one _ s),triple_scale]; ring
    have h3 : triple U (graded a f) (graded b g) (takeSite i (graded c h)) =
        c * triple U (graded a f) (graded b g) (graded c (takeSite i h)) := by
      rw [triple_congr (fun s _ => one _ s) (fun s _ => one _ s) (take c h),triple_scale]; ring
    rw [h1,h2,h3]
    have b1 := mul_le_mul_of_nonneg_left
      (ih (takeSite i f) g h (fun _ => hf _) hg hh) ha
    have b2 := mul_le_mul_of_nonneg_left
      (ih f (takeSite i g) h hf (fun _ => hg _) hh) hb
    have b3 := mul_le_mul_of_nonneg_left
      (ih f g (takeSite i h) hf hg (fun _ => hh _)) hc
    refine (add_le_add (add_le_add b1 b2) b3).trans ?_
    rw [energy_insert hi,energy_insert hi,energy_insert hi]
    have en (f : Finset ι → ℝ) : 0 ≤ energy U f := energy_nn _ _
    have key := hs (√(energy U (takeSite i f))) (√(energy U f)) (√(energy U (takeSite i g)))
      (√(energy U g)) (√(energy U (takeSite i h))) (√(energy U h))
    rw [Real.sq_sqrt (en _),Real.sq_sqrt (en _),Real.sq_sqrt (en _),Real.sq_sqrt (en _),
      Real.sq_sqrt (en _),Real.sq_sqrt (en _)] at key
    rw [← Real.sqrt_mul (add_nonneg (en _) (en _)),
      ← Real.sqrt_mul (mul_nonneg (add_nonneg (en _) (en _)) (add_nonneg (en _) (en _)))]
    apply Real.le_sqrt_of_sq_le
    refine le_trans (le_of_eq ?_) (key.trans (le_of_eq ?_)) <;> ring

/-- The weights belonging to pair numbers `a`, `b`, `c`. Their product over all pairs is the
reciprocal of the bound. -/
def pairWeight (a b c : ℝ) : ℝ := √(a+b+c) * (√a / (√(a+b) * √(a+c)))

theorem site_weights {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    SiteBound (pairWeight a b c) (pairWeight b a c) (pairWeight c a b) := by
  intro x u y v z w
  have key := site_bound ha hb hc (x/√a) (u/√(b+c)) (y/√b) (v/√(a+c)) (z/√c) (w/√(a+b))
  have root {t : ℝ} (ht : 0 ≤ t) (r : ℝ) : t * (r/√t) = √t * r := by
    rcases ht.eq_or_lt with h|h
    · simp [← h]
    · have := Real.sqrt_pos.mpr h
      field_simp
      rw [Real.sq_sqrt ht,mul_comm]
  have cap {t : ℝ} (ht : 0 ≤ t) (r : ℝ) : t * (r/√t)^2 ≤ r^2 := by
    rcases ht.eq_or_lt with h|h
    · simp [← h,sq_nonneg]
    · rw [div_pow,Real.sq_sqrt ht]
      apply le_of_eq; field_simp
  have hs := Real.sq_sqrt (show 0 ≤ a+b+c by positivity)
  have e : (pairWeight a b c*x*v*w + pairWeight b a c*u*y*w + pairWeight c a b*u*v*z)^2 =
      (a+b+c) * (a*(x/√a)*(v/√(a+c))*(w/√(a+b)) + b*(u/√(b+c))*(y/√b)*(w/√(a+b)) +
        c*(u/√(b+c))*(v/√(a+c))*(z/√c))^2 := by
    rw [root ha,show b*(u/√(b+c))*(y/√b) = b*(y/√b)*(u/√(b+c)) by ring,root hb,
      show c*(u/√(b+c))*(v/√(a+c))*(z/√c) = c*(z/√c)*(u/√(b+c))*(v/√(a+c)) by ring,root hc]
    conv_rhs => rw [← hs,← mul_pow]
    unfold pairWeight
    rw [show b+a+c = a+b+c by ring,show c+a+b = a+b+c by ring,add_comm b a,add_comm c a,
      add_comm c b]
    congr 1
    ring
  rw [e]
  refine key.trans ?_
  refine mul_le_mul (mul_le_mul (add_le_add (cap ha x) (cap (add_nonneg hb hc) u))
    (add_le_add (cap hb y) (cap (add_nonneg ha hc) v)) (by positivity) (by positivity))
    (add_le_add (cap hc z) (cap (add_nonneg ha hb) w)) (by positivity) (by positivity)

/-- The weights in the limit of many holes. -/
theorem site_limit {a b : ℝ} (h : a^2 + b^2 = 1) : SiteBound a b 1 := by
  intro x u y v z w
  have h1 : (a*(x*v) + b*(u*y))^2 ≤ (x*v)^2 + (u*y)^2 := by
    nlinarith [sq_nonneg (a*(u*y) - b*(x*v))]
  have h2 : (w*(a*(x*v)+b*(u*y)) + z*(u*v))^2 ≤
      (w^2+z^2) * ((a*(x*v)+b*(u*y))^2 + (u*v)^2) := by
    nlinarith [sq_nonneg (w*(u*v) - z*(a*(x*v)+b*(u*y)))]
  have h3 : (w^2+z^2) * ((a*(x*v)+b*(u*y))^2 + (u*v)^2) ≤
      (w^2+z^2) * ((x*v)^2 + (u*y)^2 + (u*v)^2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h4 : (w^2+z^2) * ((x*v)^2 + (u*y)^2 + (u*v)^2) ≤
      (x^2+u^2) * (y^2+v^2) * (z^2+w^2) := by
    nlinarith [mul_nonneg (add_nonneg (sq_nonneg w) (sq_nonneg z)) (sq_nonneg (x*y))]
  refine le_trans (le_of_eq ?_) (h2.trans (h3.trans h4))
  ring

end
end B26
