import Spectral
import ColorCorner
import NoThree

/-!
# Mixing coefficients are marginal overlaps

The coefficient of t^k in the two-color polynomial of forms x and y is
the trace of the product of their k-particle marginals. Both sides are
a sum over the set of orbitals left in the first color.
-/
namespace B26.Color
open Finset B26.Fock
open scoped ComplexConjugate
noncomputable section
variable {ι : Type} [LinearOrder ι]

omit [LinearOrder ι] in
lemma sign_empty [LinearOrder ι] (b : Finset ι) : sign ∅ b = 1 := by simp [sign]

lemma cut_empty (x : State ι) : cut x ∅ = x := by
  funext b
  simp [cut, sign]

lemma cut_ann (x : State ι) (j : ι) (a : Finset ι) :
    cut (ann j x) a = if j ∈ a then 0 else phase j a • cut x (insert j a) := by
  funext b
  by_cases ha : j ∈ a
  · simp [cut, ann, ha]
  rw [if_neg ha, Pi.smul_apply, smul_eq_mul, cut, cut]
  by_cases hd : Disjoint a b
  · by_cases hb : j ∈ b
    · simp [hd, ann, hb, disjoint_insert_left]
    · rw [if_pos hd, if_pos (disjoint_insert_left.mpr ⟨hb, hd⟩), ann, if_neg (by simp [ha, hb]),
        insert_union]
      have e : phase j (a ∪ b) = phase j a * phase j b := by
        have h := phase_join j (show a ⊆ a ∪ b from subset_union_left)
        rwa [union_sdiff_cancel_left hd, eq_comm] at h
      rw [e, sign, sign, prod_insert ha]
      ring
  · rw [if_neg hd, if_neg (fun h => hd (disjoint_insert_left.mp h).2), mul_zero]

variable [Fintype ι]

lemma rightCut_phase (j : ι) (a : Finset ι) (u y : State ι) :
    Fock.sq (rightCut (phase j a • u) y) = Fock.sq (rightCut u y) := by
  have e : rightCut (phase j a • u) y = phase j a • rightCut u y := by
    funext b
    simp only [rightCut, Pi.smul_apply, smul_eq_mul, map_mul, mul_sum, mul_assoc]
    simp [phase]
  rw [e, sq_eq, sq_eq]
  refine sum_congr rfl fun s _ => ?_
  simp [phase]

/-- Removing l orbitals in sequence repeats each removed set l! times. -/
theorem ordered_sets (l : ℕ) (x y : State ι) :
    ordered l x x y y =
      (l.factorial : ℝ) * ∑ a : Finset ι with a.card = l, Fock.sq (rightCut (cut x a) y) := by
  induction l generalizing x with
  | zero =>
    rw [ordered_diag, Nat.factorial_zero, Nat.cast_one, one_mul,
      show (univ.filter fun a : Finset ι => a.card = 0) = {∅} by ext a; simp,
      sum_singleton, cut_empty]
  | succ l ih =>
    rw [ordered]
    simp_rw [ih, cut_ann]
    rw [← mul_sum, Nat.factorial_succ, Nat.cast_mul, mul_comm ((l+1 : ℕ) : ℝ), mul_assoc]
    congr 1
    have zero (y : State ι) : Fock.sq (rightCut (0 : State ι) y) = 0 := by
      have e : rightCut (0 : State ι) y = 0 := by funext b; simp [rightCut]
      rw [e, sq_eq]; simp
    have move (j : ι) :
        (∑ a : Finset ι with a.card = l,
          Fock.sq (rightCut (if j ∈ a then 0 else phase j a • cut x (insert j a)) y)) =
        ∑ b : Finset ι with b.card = l+1, if j ∈ b then Fock.sq (rightCut (cut x b) y) else 0 := by
      rw [← sum_filter, filter_filter]
      have h (a : Finset ι) :
          Fock.sq (rightCut (if j ∈ a then 0 else phase j a • cut x (insert j a)) y) =
          if j ∉ a then Fock.sq (rightCut (cut x (insert j a)) y) else 0 := by
        by_cases ha : j ∈ a
        · simp [ha, zero]
        · simp [ha, rightCut_phase]
      simp_rw [h]
      rw [← sum_filter, filter_filter]
      refine sum_bij' (fun a _ => insert j a) (fun b _ => b.erase j) ?_ ?_ ?_ ?_ ?_
      · intro a ha
        simp only [mem_filter, mem_univ, true_and] at ha ⊢
        exact ⟨by rw [card_insert_of_notMem ha.2, ha.1], mem_insert_self ..⟩
      · intro b hb
        simp only [mem_filter, mem_univ, true_and] at hb ⊢
        exact ⟨by rw [card_erase_of_mem hb.2, hb.1]; omega, by simp⟩
      · intro a ha
        exact erase_insert (mem_filter.mp ha).2.2
      · intro b hb
        exact insert_erase (mem_filter.mp hb).2.2
      · intro a _
        rfl
    simp_rw [move]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun b hb => ?_
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul,
      (mem_filter.mp hb).2]

lemma holes_twice {p q : ℕ} {x : State ι} (hx : Degree p x) (hd : Fintype.card ι = p+q) :
    holes (holes x) = ((-1:ℝ)^(q*p)) • x := by
  have h : ip (holes (holes x)) x = (-1:ℝ)^(q*p) * Fock.sq x := by
    rw [← volume_left, wedge_swap (holes_degree hd hx) hx]
    have e := volume_right x x
    rw [Pi.smul_apply, Complex.real_smul, Complex.re_ofReal_mul, e]
    rfl
  have s2 : ((-1:ℝ)^(q*p))^2 = 1 := by rw [pow_right_comm, neg_sq, one_pow, one_pow]
  have hz : Fock.sq ((-(-1:ℝ)^(q*p)) • x + holes (holes x)) = 0 := by
    rw [sq_expand, holes_sq, holes_sq, ip_comm, h]
    linear_combination (-Fock.sq x) * s2
  rw [sq_zero_iff, neg_smul, add_comm, ← sub_eq_add_neg, sub_eq_zero] at hz
  exact hz

lemma cut_smul (a : ℝ) (u v : State ι) : rightCut u (a • v) = a • rightCut u v := by
  funext b
  simp only [rightCut, cut, Pi.smul_apply, Complex.real_smul, mul_sum]
  refine sum_congr rfl fun c _ => ?_
  split <;> ring

/-- Filling the holes of y turns contraction by u into multiplication. -/
lemma sq_wedge_holes {p q r : ℕ} {u y : State ι} (hu : Degree p u) (hy : Degree q y)
    (hd : Fintype.card ι = q+r) :
    Fock.sq (wedge u (holes y)) = Fock.sq (rightCut u y) := by
  have e := cut_holes (holes_degree hd hy) u
  rw [holes_twice hy hd, cut_smul] at e
  have f := congrArg Fock.sq e
  rw [sq_scale, holes_sq, pow_right_comm, neg_sq, one_pow, one_pow, one_mul] at f
  rw [f, swap_energy hu (holes_degree hd hy)]

omit [Fintype ι] in
lemma shear_flat (a c d f : Bool) :
    minor (shear 1) (occupancy a false c) (occupancy d false f) =
      if (a = true → d = true) ∧ (f = true → c = true) ∧
        ((d = true ∧ a ≠ true) ↔ (c = true ∧ f ≠ true)) then 1 else 0 := by
  cases a <;> cases c <;> cases d <;> cases f <;>
    simp [minor, occupancy, pair, first, second, shear]

omit [Fintype ι] in
lemma shear_middle (a c d f : Bool) :
    minor (shear 1) (occupancy a true c) (occupancy d false f) = 0 := by
  cases a <;> cases c <;> cases d <;> cases f <;>
    simp [minor, occupancy, pair, first, second, shear]

lemma block_shear (a c d f : Finset ι) :
    block (shear 1) (a,∅,c) (d,∅,f) = if a ⊆ d ∧ f ⊆ c ∧ d \ a = c \ f then 1 else 0 := by
  simp only [block, site, notMem_empty, decide_false, shear_flat, decide_eq_true_eq,
    Fintype.prod_ite_zero, prod_const_one, forall_and, Ne]
  simp only [Finset.ext_iff, subset_iff, mem_sdiff]

lemma block_shear_middle (a b c d f : Finset ι) (hb : b ≠ ∅) :
    block (shear 1) (a,b,c) (d,∅,f) = 0 := by
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hb
  refine prod_eq_zero (mem_univ i) ?_
  simp only [site, hi, notMem_empty, decide_true, decide_false, shear_middle]

omit [Fintype ι] in
lemma sign_join {a b : Finset ι} (h : Disjoint a b) (c : Finset ι) :
    sign (a ∪ b) c = sign a c * sign b c := by rw [sign, prod_union h]; rfl

/-- Moving particles from the first color to the last removes a set from x
and multiplies it into v. -/
theorem act_shear (x v : State ι) (a b c : Finset ι) :
    act (shear 1) (amp x vacuum v) (a,b,c) =
      if b = ∅ then sign a c * wedge (cut x a) v c else 0 := by
  have mid (d e f : Finset ι) (he : e ≠ ∅) : amp x vacuum v (d,e,f) = 0 := by
    simp [amp, vacuum, he]
  have red : act (shear 1) (amp x vacuum v) (a,b,c) =
      ∑ d, ∑ f, block (shear 1) (a,b,c) (d,∅,f) * amp x vacuum v (d,∅,f) := by
    simp only [act, Fintype.sum_prod_type]
    refine sum_congr rfl fun d _ => ?_
    refine sum_eq_single_of_mem ∅ (mem_univ _) fun e _ he => ?_
    exact sum_eq_zero fun f _ => by rw [mid d e f he, mul_zero]
  rw [red]
  by_cases hb : b = ∅
  swap
  · rw [if_neg hb]
    exact sum_eq_zero fun d _ => sum_eq_zero fun f _ => by
      rw [block_shear_middle a b c d f hb, zero_mul]
  subst hb
  rw [if_pos rfl]
  simp only [block_shear, ite_mul, one_mul, zero_mul]
  rw [← Fintype.sum_prod_type (f := fun u : Finset ι × Finset ι =>
    if a ⊆ u.1 ∧ u.2 ⊆ c ∧ u.1 \ a = c \ u.2 then amp x vacuum v (u.1,∅,u.2) else 0),
    ← sum_filter, wedge, mul_sum]
  symm
  have drop : (∑ g ∈ c.powerset, sign a c * (sign g (c \ g) * cut x a g * v (c \ g))) =
      ∑ g ∈ c.powerset with Disjoint a g,
        sign a c * (sign g (c \ g) * cut x a g * v (c \ g)) := by
    rw [sum_filter]
    refine sum_congr rfl fun g _ => ?_
    split
    · rfl
    next h => simp [cut, h]
  rw [drop]
  refine sum_bij' (fun g _ => (a ∪ g, c \ g)) (fun u _ => u.1 \ a) ?_ ?_ ?_ ?_ ?_
  · intro g hg
    simp only [mem_filter, mem_powerset, mem_univ, true_and] at hg ⊢
    exact ⟨subset_union_left, sdiff_subset, by
      rw [union_sdiff_cancel_left hg.2, Finset.sdiff_sdiff_eq_self hg.1]⟩
  · intro u hu
    simp only [mem_filter, mem_powerset, mem_univ, true_and] at hu ⊢
    exact ⟨by rw [hu.2.2]; exact sdiff_subset, disjoint_sdiff⟩
  · intro g hg
    exact union_sdiff_cancel_left (mem_filter.mp hg).2
  · rintro ⟨d,f⟩ hu
    simp only [mem_filter, mem_univ, true_and] at hu
    simp only [Prod.mk.injEq]
    exact ⟨union_sdiff_of_subset hu.1, by rw [hu.2.2, Finset.sdiff_sdiff_eq_self hu.2.1]⟩
  · intro g hg
    simp only [mem_filter, mem_powerset] at hg
    have e1 : sign a c = sign a g * sign a (c \ g) := by
      rw [sign_union a (disjoint_sdiff), union_sdiff_of_subset hg.1]
    have e2 := sign_join hg.2 (c \ g)
    have e3 : sign a (∅ : Finset ι) = 1 := by simp [sign, phase]
    have e4 : sign (a ∪ g) (∅ : Finset ι) = 1 := by simp [sign, phase]
    simp only [amp, shuffle, vacuum, cut, if_pos hg.2, if_true, e4, sign_empty, e2, e1]
    linear_combination (sign a (c \ g) * sign g (c \ g) * x (a ∪ g) * v (c \ g)) * sign_sq a g

omit [Fintype ι] in
lemma cut_degree {p : ℕ} {x : State ι} (hx : Degree p x) (a : Finset ι) :
    Degree (p - a.card) (cut x a) := by
  intro b hb
  unfold cut
  split
  next h => rw [hx _ (by rw [card_union_of_disjoint h]; omega), mul_zero]
  next => rfl

omit [Fintype ι] in
lemma cut_large {p : ℕ} {x : State ι} (hx : Degree p x) {a : Finset ι} (ha : p < a.card) :
    cut x a = 0 := by
  funext b
  unfold cut
  split
  next h => rw [hx _ (by rw [card_union_of_disjoint h]; omega), mul_zero]; rfl
  next => rfl

theorem mass_trace {p q r k : ℕ} {x y : State ι} (hx : Degree p x) (hy : Degree q y)
    (hd : Fintype.card ι = q+r) (hk : k ≤ p) :
    mass p (act (shear 1) (amp x vacuum (holes y))) k = Ladder.traceMoment p k x y := by
  have e (s : Config ι) : Complex.normSq (act (shear 1) (amp x vacuum (holes y)) s) =
      if s.2.1 = ∅ then ‖wedge (cut x s.1) (holes y) s.2.2‖^2 else 0 := by
    obtain ⟨a,b,c⟩ := s
    rw [act_shear, Complex.normSq_eq_norm_sq]
    split
    · simp [sign, phase, norm_prod]
    · simp
  rw [mass, sum_filter]
  simp only [e, Fintype.sum_prod_type]
  have inner (a : Finset ι) :
      (∑ b : Finset ι, ∑ c : Finset ι, if p - a.card = k then
        (if b = ∅ then ‖wedge (cut x a) (holes y) c‖^2 else 0) else 0) =
      if p - a.card = k then Fock.sq (rightCut (cut x a) y) else 0 := by
    split
    · rw [sum_eq_single_of_mem ∅ (mem_univ _) (fun b _ hb => by simp [hb])]
      simp only [if_true]
      rw [← sq_eq, sq_wedge_holes (cut_degree hx a) hy hd]
    · simp
  simp only [inner]
  rw [Ladder.traceMoment, ordered_sets, mul_div_cancel_left₀ _ (by positivity), sum_filter]
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : p < a.card
  · have z : Fock.sq (rightCut (cut x a) y) = 0 := by
      rw [cut_large hx ha]
      have e : rightCut (0 : State ι) y = 0 := by funext b; simp [rightCut]
      rw [e, sq_eq]; simp
    simp [z]
  · exact if_congr (by omega) rfl rfl

/-- The two-color polynomial of x and y lists the overlaps of their marginals. -/
theorem probe_trace {p q r : ℕ} {x y w : State ι} (hx : Degree p x) (hy : Degree q y)
    (nw : Fock.sq w = 1) (hd : Fintype.card ι = q+r) (z : ℂ) :
    evaluate (probe z) (orbit x y w) =
      ∑ k ∈ range (p+1), (Ladder.traceMoment p k x y : ℂ) * z^k := by
  rw [probe_spectator x y (nw.trans vac_sq.symm), probe_orbit hx hy vac_deg]
  exact sum_congr rfl fun k hk => by rw [mass_trace hx hy hd (mem_range_succ_iff.mp hk)]

end
end B26.Color
