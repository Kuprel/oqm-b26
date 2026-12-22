import B26.Harmonic
/-!
Norm identities for the orthogonal projections in the alternating chain.
-/
namespace B26.Color.Ladder
open Finset B26.Fock
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι]
variable {p q r i j k : ℕ} {f g : Kernel ι}

lemma normAt_nn (l : ℕ) (f : Kernel ι) : 0 ≤ normAt l f :=
  div_nonneg (dot_nonneg ..) (by positivity)

lemma projection_orthogonal (h : Eigen (q+1) 0 f) (g : Kernel ι) :
    dot (q+1) (up g) f = 0 := by
  have hn : dot q (down f) (down f) = 0 := by
    have e := dot_eigen h f
    rw [dot_adj,zero_mul] at e
    exact (mul_eq_zero.mp e).resolve_left (by positivity)
  have co (t : ℝ) : 0 ≤ dot q g g + 2*t*dot q g (down f) := by
    have h₁ := dot_nonneg q (g + t • down f)
    rw [dot_add, dot_scale, dot_comm q g, dot_add, dot_scale, dot_comm q (down f) g,
      dot_comm q (down f) (g + _), dot_add, dot_scale, hn] at h₁
    linarith
  rw [dot_adj]
  by_cases he : dot q g (down f) = 0
  · rw [he,mul_zero]
  have hh := co ((-1 - dot q g g)/dot q g (down f))
  rw [mul_assoc,div_mul_cancel₀ _ he] at hh
  linarith [dot_nonneg q g]

lemma norm_up (hm : Maps (q+1) p f)
    (hd : Fintype.card ι = q+1+p+r) :
    normAt (q+1+1) (up f) = r * normAt (q+1) f + normAt q (down f) := by
  have e : dot (q+1) (down (up f)) f =
      dot (q+1) ((r:ℝ) • f + up (down f)) f :=
    dot_congr (fun _ hw => commutator hm hd hw) f
  unfold normAt
  rw [dot_adj, dot_comm _ f,e,dot_add,dot_scale,dot_adj,Nat.factorial_succ,
    Nat.factorial_succ]
  push_cast
  have hn : (q.factorial:ℝ) ≠ 0 := by positivity
  field_simp

theorem energy_step (hm : Maps (q+1) p g)
    (hd : Fintype.card ι = q+1+p+r) (h : Eigen (q+1+1) 0 (down f - up g)) :
    normAt (q+1+1) (down f) = normAt (q+1+1) (down f - up g) +
      r * normAt (q+1) g + normAt q (down g) := by
  rw [add_assoc (normAt _ _),← norm_up hm hd]
  have e := projection_orthogonal h g
  unfold normAt
  rw [← add_div]
  congr 1
  rw [dot_sub,e,sub_zero,dot_comm _ (down f) (down f - up g),dot_sub,dot_comm _ (up g) (down f)]
  rw [dot_comm _ (up g),dot_sub] at e
  linarith

end
end B26.Color.Ladder

/-! A one-step criterion using the projected energy at each level. -/
namespace B26.Color.Ladder
open Finset
noncomputable section
variable {a b c n k : ℕ} {u v : ℕ → ℝ}

def capacity (a b c k : ℕ) : ℝ := ((a:ℝ)+c+k)*(b+c+(k:ℝ))
def free (a b k : ℕ) : ℝ := ((a:ℝ)-k)*((b:ℝ)-k)
def benchmark (a b c k : ℕ) : ℝ := capacity a b c k * comparison a b c k

lemma cap_gap (a b c k : ℕ) :
    capacity a b c k - free a b k = ((a:ℝ)+b+c)*(c+2*(k:ℝ)) := by
  unfold capacity free
  ring

lemma bench_step (hc : 0 < c) (a b k : ℕ) :
    benchmark a b c (k+1) = free a b k * comparison a b c k := by
  unfold benchmark capacity free comparison
  simp only [fracSeq]
  push_cast
  rw [← add_assoc ((a:ℝ)+c) k 1,← add_assoc ((b:ℝ)+c) k 1]
  field_simp

lemma dim_nn (c k : ℕ) : 0 ≤ dimSeq c k := by
  induction k with
  | zero => rw [dimSeq]; norm_num
  | succ k ih => rw [dimSeq]; positivity

lemma dim_grow (hc : 0 < c) (k : ℕ) : dimSeq c k ≤ dimSeq c (k+1) := by
  rw [dimSeq]
  apply le_mul_of_one_le_right (dim_nn _ _)
  have he : 1 ≤ ((c:ℝ)+k) / (k+1:ℝ) := by
    have hu : (1:ℝ) ≤ c := by exact_mod_cast hc
    rw [one_le_div (by positivity)]
    linarith
  exact one_le_pow₀ he

lemma bench_bound (hab : a ≤ b) (hc : 0 < c)
    (hv : v 0 = benchmark a b c 0)
    (hu : ∀ k ≤ a, (capacity a b c k - free a b k) * u k + v (k+1) ≤ v k)
    (ht : ∀ k ≤ a, v (k+1) ≤ free a b k * u k)
    (hn : n ≤ a+1) : v n ≤ benchmark a b c n := by
  induction n with
  | zero => exact hv.le
  | succ n ih =>
    have ha : n ≤ a := by omega
    have hb : n ≤ b := le_trans ha hab
    have hf : 0 ≤ free a b n :=
      mul_nonneg (sub_nonneg.mpr (by exact_mod_cast ha)) (sub_nonneg.mpr (by exact_mod_cast hb))
    have hg : 0 < capacity a b c n - free a b n := by rw [cap_gap]; positivity
    have h₁ := mul_le_mul_of_nonneg_left ((hu n ha).trans (ih (by omega))) hf
    have h₂ := mul_le_mul_of_nonneg_left (ht n ha) hg.le
    rw [bench_step hc]
    apply le_of_mul_le_mul_left _ (show 0 < capacity a b c n from by linarith)
    unfold benchmark at h₁
    linarith only [h₁,h₂]

end
end B26.Color.Ladder

namespace B26.Color.Ladder
open Finset
noncomputable section
variable {a b c n k : ℕ} {u v : ℕ → ℝ}

lemma comparison_cost (hc : 0 < c) (a b k : ℕ) :
    (((a:ℝ)+b+c)*c)*multSeq c k = dimSeq c k * (capacity a b c k - free a b k) := by
  rw [cap_gap,multSeq]
  field_simp

lemma abel_partial (hab : a ≤ b) (hc : 0 < c)
    (hv : v 0 = benchmark a b c 0)
    (hu : ∀ k ≤ a, (capacity a b c k - free a b k) * u k + v (k+1) ≤ v k)
    (ht : ∀ k ≤ a, v (k+1) ≤ free a b k * u k)
    (hn : n ≤ a+1) :
    (((a:ℝ)+b+c)*c) * ∑ k ∈ range n, multSeq c k * (u k - comparison a b c k) ≤
      dimSeq c n * (benchmark a b c n - v n) := by
  induction n with
  | zero => simp [hv]
  | succ n ih =>
    have ha : n ≤ a := by omega
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (dim_grow hc n)
      (sub_nonneg.mpr (bench_bound hab hc hv hu ht hn)))
    rw [sum_range_succ, mul_add, ← mul_assoc _ (multSeq c n), comparison_cost hc]
    refine le_trans (add_le_add (ih (by omega)) (le_refl _)) ?_
    rw [mul_assoc (dimSeq _ _) _ (u n - _),← mul_add]
    apply mul_le_mul_of_nonneg_left _ (dim_nn ..)
    rw [bench_step hc]
    unfold benchmark
    linarith only [hu n ha]

theorem projected_comparison (hab : a ≤ b) (hc : 0 < c)
    (hv : v 0 = benchmark a b c 0)
    (he : 0 ≤ v (a+1))
    (hu : ∀ k ≤ a, (capacity a b c k - free a b k) * u k + v (k+1) ≤ v k)
    (ht : ∀ k ≤ a, v (k+1) ≤ free a b k * u k) :
    ∑ k ∈ range (a+1), multSeq c k * u k ≤ yang a b c := by
  have h := abel_partial hab hc hv hu ht (le_refl (a+1))
  rw [bench_step hc,show free a b a = 0 by simp [free],zero_mul,zero_sub] at h
  simp only [mul_sub (multSeq _ _),sum_sub_distrib,weighted_yang hc] at h
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right
    (h.trans (mul_nonpos_of_nonneg_of_nonpos (dim_nn ..) (neg_nonpos.mpr he)))
    (by positivity))

end
end B26.Color.Ladder

namespace B26.Color.Ladder
open Finset B26.Fock
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι]
variable {a b c k : ℕ} {u : ℕ → Kernel ι}

def cost (a : ℕ) (u : ℕ → Kernel ι) (k : ℕ) : ℝ :=
  normAt (2*a+1-2*k) (u k)

def used (a b c : ℕ) (u : ℕ → Kernel ι) : ℕ → ℝ
  | 0 => benchmark a b c 0
  | k+1 => ((a:ℝ)+b+c)/2 * normAt (2*a+1-(2*k+1)) (up (u (k+1)))

lemma used_last (a b c : ℕ) (u : ℕ → Kernel ι) :
    used a b c u (a+1) = 0 := by
  simp [used,normAt,dot,up_apply,vac_drop vac_deg,ip]

lemma projected_energy (a b c : ℕ) (u : ℕ → Kernel ι)
    (hm : ∀ k ≤ a, Maps (2*a+1-2*k) (2*b+1-2*k) (u k))
    (he : ∀ k < a, Eigen (2*a+1-(2*k+1)) 0 (down (u k) - up (u (k+1))))
    (hd : Fintype.card ι = 2*a+1+(2*b+1)+2*c)
    (hab : a ≤ b) {k : ℕ} (hk : k ≤ a) :
    used a b c u (k+1) ≤ ((a:ℝ)+b+c)/2 * normAt (2*a-2*k) (down (u k)) := by
  rcases hk.eq_or_lt with hk|hk
  · rw [hk,used_last]; exact mul_nonneg (by positivity) (normAt_nn ..)
  have hg := hm (k+1) hk
  have hf := he k hk
  let l := 2*a-2*(k+1)
  have eq : 2*a+1-2*(k+1) = l+1 := by unfold l; omega
  rw [eq] at hg
  have hq : 2*a+1-(2*k+1) = l+1+1 := by unfold l; omega
  rw [hq] at hf
  have h₀ : Fintype.card ι = l+1+(2*b+1-2*(k+1))+(2*c+4*(k+1)) := by unfold l; omega
  rw [used,hq,show 2*a-2*k=l+1+1 by unfold l; omega]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [energy_step hg h₀ hf, norm_up hg h₀, add_assoc (normAt _ _)]
  exact le_add_of_nonneg_left (normAt_nn ..)

lemma used_recurrence (hm : ∀ k ≤ a, Maps (2*a+1-2*k) (2*b+1-2*k) (u k))
    (he : ∀ k < a, Eigen (2*a+1-(2*k+1)) 0 (down (u k) - up (u (k+1))))
    (hd : Fintype.card ι = 2*a+1+(2*b+1)+2*c)
    (hab : a ≤ b) (h : 0 < k) (hk : k ≤ a) :
    (capacity a b c k - free a b k) * cost a u k + used a b c u (k+1) ≤
      used a b c u k := by
  have hg := hm k hk
  rw [show 2*a+1-2*k = 2*a-2*k+1 by omega] at hg
  have h₀ : Fintype.card ι = 2*a-2*k+1+(2*b+1-2*k)+(2*c+4*k) := by omega
  have h₁ : used a b c u k =
      ((a:ℝ)+b+c)/2 * normAt (2*a-2*k+1+1) (up (u k)) := by
    cases k with
    | zero => omega
    | succ k => rw [used,show 2*a+1-(2*k+1)=2*a-2*(k+1)+1+1 by omega]
  rw [h₁, norm_up hg h₀, cap_gap, cost, show 2*a+1-2*k=2*a-2*k+1 by omega]
  refine le_trans (add_le_add (le_refl _) (projected_energy a b c u hm he hd hab hk)) ?_
  push_cast
  exact le_of_eq (by ring)

end
end B26.Color.Ladder

namespace B26.Color.Ladder
open Finset B26.Fock
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι]
variable {a b c : ℕ} {u : ℕ → Kernel ι} {x y : State ι} {D : ℝ}

lemma chain_estimate (hm : ∀ k ≤ a, Maps (2*a+1-2*k) (2*b+1-2*k) (u k))
    (he : ∀ k < a, Eigen (2*a+1-(2*k+1)) 0 (down (u k) - up (u (k+1))))
    (hd : Fintype.card ι = 2*a+1+(2*b+1)+2*c)
    (hab : a ≤ b) (hc : 0 < c) (h₀ : cost a u 0 = 1)
    (ht : ∀ k < a, used a b c u (k+1) ≤ free a b k * cost a u k) :
    sizeSum a c u ≤ yang a b c := by
  have hb (k : ℕ) (hk : k ≤ a) : used a b c u (k+1) ≤ free a b k * cost a u k := by
    rcases hk.eq_or_lt with h|h
    · rw [h,used_last,show free a b a = 0 by simp [free],zero_mul]
    exact ht k h
  refine projected_comparison (u:=cost a u) (v:=used a b c u) hab hc rfl (used_last ..).ge
    ?_ hb
  intro k hk
  rcases k.eq_zero_or_pos with h|h
  · subst k
    have h₁ := hb 0 (Nat.zero_le _)
    rw [h₀,mul_one] at h₁
    rw [h₀,mul_one,show used a b c u 0 = benchmark a b c 0 from rfl,benchmark,comparison,fracSeq,fracSeq]
    linarith only [h₁]
  exact used_recurrence hm he hd hab h hk

theorem threshold_violation (h : Worst (2*b+1) (2*a+1) (2*c) x y D)
    (hab : a ≤ b) (hc : 0 < c) :
    ∃ u : ℕ → Kernel ι, u 0 = mixedMap y x ∧ u (a+1) = 0 ∧
      (∀ k ≤ a, Maps (2*a+1-2*k) (2*b+1-2*k) (u k)) ∧
      (∀ k < a, Eigen (2*a+1-(2*k+1)) 0 (down (u k) - up (u (k+1)))) ∧
      ∃ k < a, ((a:ℝ)-k)*((b:ℝ)-k) * normAt (2*a+1-2*k) (u k) <
        ((a:ℝ)+b+c)/2 * normAt (2*a+1-(2*k+1)) (up (u (k+1))) := by
  obtain ⟨u,h₀,h₁,hm,he,hg⟩ := worst_chain h hab hc
  refine ⟨u,h₀,h₁,hm,he,?_⟩
  have hu : cost a u 0 = 1 := by
    simp only [cost, mul_zero, Nat.sub_zero, h₀, normAt, mixed_order, ordered_full h.dy,
      h.nx,h.ny,mul_one]
    exact div_self (by positivity)
  have hl : 0 ≤ lossSum a c u := by
    unfold lossSum
    exact sum_nonneg fun k hk => mul_nonneg
      (charge_nonneg hc (mem_range_succ_iff.mp hk)) (normAt_nn ..)
  by_contra! hd
  exact (not_lt_of_ge (chain_estimate hm he h.flip.dim hab hc hu
    (fun k hk => hd k hk))) (lt_of_le_of_lt (le_add_of_nonneg_right hl) hg)

end
end B26.Color.Ladder
