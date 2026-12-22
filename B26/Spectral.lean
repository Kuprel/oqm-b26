import B26.Ordering
import Mathlib.Tactic.LinearCombination

/-!
Two simultaneous contractions.  The real pairing is the real part
of the complex Hilbert-space pairing, as in the other Fock files.
-/
namespace B26.Color.Ladder
open Finset B26.Fock
noncomputable section
abbrev Kernel (ι : Type) := State ι →ₗ[ℝ] State ι

variable {ι : Type} [LinearOrder ι] [Fintype ι]
variable {p q r : ℕ} {f g : Kernel ι} {w : State ι}

def a (i : ι) : Kernel ι where
  toFun := ann i
  map_add' := ann_add i
  map_smul' := by
    intro c x
    simp only [RingHom.id_apply,← Complex.coe_smul,ann_scale]

def c (i : ι) : Kernel ι where
  toFun := cre i
  map_add' := cre_add i
  map_smul' := by
    intro t x
    simp only [RingHom.id_apply,← Complex.coe_smul,cre_scale]

omit [Fintype ι] in
lemma anti (i j : ι) : (c i).comp (c j) = -((c j).comp (c i)) := by
  apply LinearMap.ext
  intro x
  exact eq_neg_of_add_eq_zero_left (cre_index i j x)

omit [Fintype ι] in
lemma car_op (i j : ι) (x : State ι) :
    a i (c j x) = (if i=j then x else 0) - c j (a i x) :=
  eq_sub_of_add_eq (car_index i j x)

lemma num (h : Degree p w) : ∑ i, c i (a i w) = (p:ℝ) • w := number h

def down (f : Kernel ι) : Kernel ι :=
  ∑ i, (a i).comp (f.comp (c i))

def up (f : Kernel ι) : Kernel ι :=
  ∑ i, (c i).comp (f.comp (a i))

lemma down_apply (f : Kernel ι) (w : State ι) : down f w = ∑ i, a i (f (c i w)) := by
  simp only [down,LinearMap.sum_apply,LinearMap.comp_apply]

lemma up_apply (f : Kernel ι) (w : State ι) : up f w = ∑ i, c i (f (a i w)) := by
  simp only [up,LinearMap.sum_apply,LinearMap.comp_apply]

def Maps (q p : ℕ) (f : Kernel ι) : Prop :=
  ∀ ⦃u⦄, Degree q u → Degree p (f u)

lemma Maps.downward (h : Maps (q+1) (p+1) f) : Maps q p (down f) := by
  intro u hu s hs
  rw [down_apply,Finset.sum_apply]
  exact sum_eq_zero fun i _ => ann_deg (h (cre_deg hu i)) i s hs

lemma Maps.upward (h : Maps q p f) : Maps (q+1) (p+1) (up f) := by
  intro u hu s hs
  rw [up_apply,Finset.sum_apply]
  exact sum_eq_zero fun i _ => cre_deg (h (ann_deg hu i)) i s hs

theorem commutator (h : Maps q p f) (hd : Fintype.card ι = q+p+r) (hw : Degree q w) :
    down (up f) w = (r:ℝ) • f w + up (down f) w := by
  have swap (i j : ι) : a i (c j (f (a j (c i w)))) =
      (if i=j then f w - f (c i (a i w)) - c i (a i (f w)) else 0) +
      c j (a i (f (c i (a j w)))) := by
    rw [car_op j i,car_op i j]
    by_cases hij : i=j
    · subst j
      simp only [ite_true,map_sub]
      rw [sub_sub_eq_add_sub]
      exact (sub_add_eq_add_sub _ _ _).symm
    simp only [if_neg hij,if_neg (Ne.symm hij),zero_sub,map_neg,neg_neg,zero_add]
  have h1 : ∑ i, f (c i (a i w)) = (q:ℝ) • f w := by rw [← map_sum,num hw,map_smul]
  have h2 : ∑ i : ι, f w = ((q:ℝ)+p+r) • f w := by
    rw [sum_const,card_univ,hd,← Nat.cast_smul_eq_nsmul ℝ]
    push_cast
    rfl
  simp only [down_apply,up_apply,map_sum,swap,sum_add_distrib,sum_ite_eq,
    mem_univ,if_true,sum_sub_distrib,h1,num (h hw),h2]
  congr 1
  · rw [← sub_smul,← sub_smul,show (q:ℝ)+p+r-q-p=r by ring]
  · rw [sum_comm]

end
end B26.Color.Ladder

/-! Pairing of two maps, summed over ordered Slater determinants. -/
namespace B26.Color.Ladder
open Finset B26.Fock
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι]
variable {p q r : ℕ} {f g : Kernel ι} {w : State ι}

def dot : ℕ → Kernel ι → Kernel ι → ℝ
  | 0, f, g => ip (f vacuum) (g vacuum)
  | q+1, f, g => ∑ i, dot q (f.comp (c i)) (g.comp (c i))

lemma dot_comm (q : ℕ) (f g : Kernel ι) : dot q f g = dot q g f := by
  induction q generalizing f g with
  | zero => exact ip_comm _ _
  | succ q ih => exact sum_congr rfl fun i _ => ih (f.comp (c i)) (g.comp (c i))

lemma dot_nonneg (q : ℕ) (f : Kernel ι) : 0 ≤ dot q f f := by
  induction q generalizing f with
  | zero => exact sq_nn _
  | succ q ih => exact sum_nonneg fun i _ => ih (f.comp (c i))

lemma dot_add (q : ℕ) (f g h : Kernel ι) : dot q (f+g) h = dot q f h + dot q g h := by
  induction q generalizing f g h with
  | zero => exact ip_add _ _ _
  | succ q ih => simp only [dot, LinearMap.add_comp, ih, sum_add_distrib]

lemma dot_scale (q : ℕ) (b : ℝ) (f g : Kernel ι) : dot q (b • f) g = b * dot q f g := by
  induction q generalizing f g with
  | zero => exact ip_smul _ _ _
  | succ q ih => simp only [dot, LinearMap.smul_comp, ih, mul_sum]

lemma dot_sub (q : ℕ) (f g h : Kernel ι) : dot q (f-g) h = dot q f h - dot q g h := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ g, dot_add, dot_scale, neg_one_mul, sub_eq_add_neg]

lemma dot_zero (q : ℕ) (h : Kernel ι) : dot q 0 h = 0 := by
  simpa using dot_scale q 0 h h

lemma dot_sum {α : Type} (s : Finset α) (q : ℕ) (u : α → Kernel ι) (g : Kernel ι) :
    dot q (∑ i ∈ s, u i) g = ∑ i ∈ s, dot q (u i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dot_zero]
  | @insert i s hi ih => rw [sum_insert hi,dot_add,ih,sum_insert hi]

lemma dot_congr (h : ∀ ⦃u⦄, Degree q u → f u = g u) (t : Kernel ι) :
    dot q f t = dot q g t := by
  induction q generalizing f g t with
  | zero => rw [dot,dot,h vac_deg]
  | succ q ih =>
    rw [dot,dot]
    refine sum_congr rfl fun i _ => ih ?_ _
    intro u hu
    exact h (cre_deg hu i)

lemma dot_left (q : ℕ) (i : ι) (f g : Kernel ι) :
    dot q ((c i).comp f) g = dot q f ((a i).comp g) := by
  induction q generalizing f g with
  | zero => exact adjoint _ _ _
  | succ q ih =>
    rw [dot,dot]
    exact sum_congr rfl fun j _ => ih (f.comp (c j)) (g.comp (c j))

lemma dot_right (q : ℕ) (i : ι) (f g : Kernel ι) :
    dot (q+1) (f.comp (a i)) g = ((q:ℝ)+1) * dot q f (g.comp (c i)) := by
  induction q generalizing f g with
  | zero =>
    have hv (j : ι) : (a i) (c j vacuum) = if i=j then vacuum else 0 := by
      rw [car_op,show a i vacuum = 0 from vac_ann _,map_zero,sub_zero]
    simp only [dot,LinearMap.comp_apply,hv,Nat.cast_zero,zero_add,one_mul]
    rw [sum_eq_single i]
    · rw [if_pos rfl]
    · intro j _ hj
      simp [Ne.symm hj,ip]
    · simp
  | succ q ih =>
    have h (j : ι) :
        dot (q+1) ((f.comp (a i)).comp (c j)) (g.comp (c j)) =
        (if i=j then dot (q+1) f (g.comp (c j)) else 0) +
        ((q:ℝ)+1) * dot q (f.comp (c j)) ((g.comp (c i)).comp (c j)) := by
      have h1 : ((f.comp (a i)).comp (c j)) =
          (if i=j then f else 0) - (f.comp (c j)).comp (a i) := by
        apply LinearMap.ext
        intro v
        by_cases h : i=j <;> simp only [LinearMap.comp_apply,LinearMap.sub_apply,
          car_op,h,ite_true,ite_false,map_sub,map_zero,LinearMap.zero_apply]
      have h2 : (g.comp (c j)).comp (c i) = (-1:ℝ) • ((g.comp (c i)).comp (c j)) := by
        rw [LinearMap.comp_assoc,anti, LinearMap.comp_neg, ← LinearMap.comp_assoc]
        apply LinearMap.ext
        intro u
        change -(((g.comp (c i)).comp (c j)) u) = (-1:ℝ) • (((g.comp (c i)).comp (c j)) u)
        exact (neg_one_smul ℝ _).symm
      rw [h1,dot_sub,ih,h2,dot_comm q,dot_scale,dot_comm q]
      split <;> simp [dot_zero]
    rw [dot]
    simp only [h,sum_add_distrib,sum_ite_eq,mem_univ,if_true,← mul_sum]
    change dot (q+1) f (g.comp (c i)) + _ * dot (q+1) f (g.comp (c i)) = _
    push_cast
    ring

lemma dot_adj (q : ℕ) (f g : Kernel ι) :
    dot (q+1) (up f) g = ((q:ℝ)+1) * dot q f (down g) := by
  simp only [up,dot_sum,dot_left,dot_right,← mul_sum]
  rw [dot_comm q f,down,dot_sum]
  congr 1
  exact sum_congr rfl fun i _ => dot_comm q _ _

end
end B26.Color.Ladder

/-! Finite decomposition for the simultaneous contraction operator. -/
namespace B26.Color.Ladder
open Finset B26.Fock
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι]
variable {p q r i : ℕ} {f g : Kernel ι} {w : State ι}

def eigenvalue (r i : ℕ) : ℝ := i * ((r:ℝ)+i+1)

def Eigen (q : ℕ) (t₀ : ℝ) (f : Kernel ι) : Prop :=
  ∀ ⦃u⦄, Degree q u → up (down f) u = t₀ • f u

omit [Fintype ι] in
lemma vac_drop (h : Degree 0 w) (i : ι) : a i w = 0 := by
  funext s
  change ann i w s = 0
  have e : w (insert i s) = 0 := h _ (by simp)
  simp [ann,e]

lemma empty_eigen (f : Kernel ι) (r : ℕ) : Eigen 0 (eigenvalue r 0) f := by
  intro u hu
  simp [up_apply,vac_drop hu,eigenvalue]

lemma up_scale (s : ℝ) (f : Kernel ι) : up (s • f) = s • up f := by
  apply LinearMap.ext
  intro u
  simp only [up_apply,LinearMap.smul_apply,map_smul,smul_sum]

lemma down_scale (s : ℝ) (f : Kernel ι) : down (s • f) = s • down f := by
  apply LinearMap.ext
  intro u
  simp only [down_apply,LinearMap.smul_apply,map_smul,smul_sum]

def liftMode (r i : ℕ) (g : Kernel ι) : Kernel ι :=
  (eigenvalue r (i+1))⁻¹ • up g

lemma lift_degree (h : Maps q p g) (r i : ℕ) : Maps (q+1) (p+1) (liftMode r i g) := by
  intro u hu s hs
  simp only [liftMode,LinearMap.smul_apply,Pi.smul_apply,h.upward hu s hs,smul_zero]

lemma lift_cut (h : Maps q p g) (hd : Fintype.card ι = q+p+(r+2))
    (he : Eigen q (eigenvalue (r+2) i) g) (hw : Degree q w) :
    down (liftMode r i g) w = g w := by
  have heq : (↑(r+2:ℕ):ℝ)+eigenvalue (r+2) i = eigenvalue r (i+1) := by
    unfold eigenvalue
    push_cast
    ring
  have hp : 0 < eigenvalue r (i+1) := by unfold eigenvalue; positivity
  rw [liftMode,down_scale,LinearMap.smul_apply,commutator h hd hw,he hw,
    ← add_smul,heq,inv_smul_smul₀ hp.ne']

lemma lift_eigen (h : Maps q p g) (hd : Fintype.card ι = q+p+(r+2))
    (he : Eigen q (eigenvalue (r+2) i) g) :
    Eigen (q+1) (eigenvalue r (i+1)) (liftMode r i g) := by
  intro u hu
  have hp : 0 < eigenvalue r (i+1) := by unfold eigenvalue; positivity
  rw [liftMode,LinearMap.smul_apply,smul_inv_smul₀ hp.ne']
  change up (down (liftMode r i g)) u = up g u
  rw [up_apply,up_apply]
  exact sum_congr rfl fun j _ => congrArg (c j) (lift_cut h hd he (ann_deg hu j))

lemma remainder_eigen (h : ∀ ⦃u⦄, Degree q u → down f u = 0) (r : ℕ) :
    Eigen (q+1) (eigenvalue r 0) f := by
  intro u hu
  rw [up_apply,show eigenvalue r 0 = 0 by simp [eigenvalue],zero_smul]
  exact sum_eq_zero fun j _ => by rw [h (show Degree q (a j u) from ann_deg hu j),map_zero]

lemma down_sub (f g : Kernel ι) : down (f-g) = down f - down g := by
  apply LinearMap.ext
  intro u
  simp only [down_apply,LinearMap.sub_apply,map_sub,sum_sub_distrib]

lemma down_sum (s : Finset ℕ) (t : ℕ → Kernel ι) :
    down (∑ i ∈ s, t i) = ∑ i ∈ s, down (t i) := by
  apply LinearMap.ext
  intro u
  simp only [down_apply,LinearMap.sum_apply,map_sum]
  rw [sum_comm]

theorem modes (h : Maps q p f) (hpq : q ≤ p) (hd : Fintype.card ι = q+p+r) :
    ∃ v : ℕ → Kernel ι, f = ∑ i ∈ range (q+1), v i ∧
      ∀ i ∈ range (q+1), Maps q p (v i) ∧ Eigen q (eigenvalue r i) (v i) := by
  induction q generalizing p r f with
  | zero =>
    refine ⟨fun _ => f, by simp, ?_⟩
    intro i hi
    have : i = 0 := by simpa using hi
    subst i
    exact ⟨h,empty_eigen _ _⟩
  | succ q ih =>
    obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show p ≠ 0 by omega)
    have hd' : Fintype.card ι = q+p+(r+2) := by omega
    obtain ⟨v,hv,ev⟩ := ih h.downward (by omega) hd'
    let u (j : ℕ) := liftMode r j (v j)
    let t := ∑ j ∈ range (q+1), u j
    have mt : Maps (q+1) (p+1) t := by
      intro w hw s hs
      unfold t
      rw [LinearMap.sum_apply,Finset.sum_apply]
      exact sum_eq_zero fun j hj => lift_degree (ev j hj).1 r j hw s hs
    have et : Eigen (q+1) (eigenvalue r 0) (f-t) := by
      apply remainder_eigen
      intro w hw
      rw [down_sub,LinearMap.sub_apply,hv,sub_eq_zero]
      unfold t
      rw [down_sum,LinearMap.sum_apply,LinearMap.sum_apply]
      exact sum_congr rfl fun j hj => (lift_cut (ev j hj).1 hd' (ev j hj).2 hw).symm
    let out : ℕ → Kernel ι := fun n => Nat.casesOn (motive:=fun _ => Kernel ι) n (f-t) u
    refine ⟨out,?_,?_⟩
    · rw [sum_range_succ']
      change f = t + (f - t)
      rw [add_comm,sub_add_cancel]
    · rintro (_|j) hj
      · refine ⟨?_,et⟩
        intro w hw s hs
        change f w s - t w s = 0
        rw [h hw s hs,mt hw s hs,sub_self]
      · have hj' : j ∈ range (q+1) := by simpa using hj
        exact ⟨lift_degree (ev j hj').1 r j, lift_eigen (ev j hj').1 hd' (ev j hj').2⟩

end
end B26.Color.Ladder

/-! The kernel of the mixed contraction and its iterates. -/
namespace B26.Color.Ladder
open Finset B26.Fock
open scoped ComplexConjugate
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι]
variable {p q r k l : ℕ} {x y w : State ι}

def testMap (y : State ι) : Kernel ι where
  toFun u := rightCut u y
  map_add' u v := by
    funext s
    simp [rightCut,add_mul,sum_add_distrib]
  map_smul' t u := by
    funext s
    simp only [rightCut,Pi.smul_apply,Complex.real_smul,map_mul,Complex.conj_ofReal,
      RingHom.id_apply,mul_sum,mul_assoc]

def mixedMap (y x : State ι) : Kernel ι := (testMap x).comp (testMap y)

lemma mixed_apply (y x w : State ι) :
    mixedMap y x w = rightCut (rightCut w y) x := rfl

lemma mixed_degree (hy : Degree q y) (hx : Degree p x) : Maps q p (mixedMap y x) := by
  intro u hu
  have h : Degree 0 (rightCut u y) := rightCut_degree hu (by rwa [add_zero])
  exact rightCut_degree h (by rwa [zero_add])

omit [LinearOrder ι] in
lemma ext_ip {x y : State ι} (h : ∀ z, ip z x = ip z y) : x = y := by
  have e : Fock.sq (x-y) = 0 := by
    rw [Fock.sq,sub_eq_add_neg, ← neg_one_smul ℝ y]
    rw [ip_add,ip_smul,ip_comm x,ip_comm y,h]
    ring
  exact sub_eq_zero.mp ((sq_zero_iff _).mp e)

lemma cut_cre (y w : State ι) (i : ι) :
    rightCut (cre i w) y = rightCut w (ann i y) := by
  apply ext_ip
  intro z
  rw [cut_adjoint,cut_adjoint,cre_wedge_l,adjoint]

lemma cut_vac (y : State ι) : rightCut vacuum y = y := by
  apply ext_ip
  intro u
  rw [cut_adjoint,wedge_empty vac_deg,show (vacuum : State ι) ∅ = 1 by simp [vacuum],one_smul]

lemma cut_ann_right (hw : Degree l w) (i : ι) (y : State ι) :
    rightCut (cre i w) y = ((-1:ℝ)^l) • ann i (rightCut w y) := by
  apply ext_ip
  intro z
  rw [cut_adjoint,ip_comm z,ip_smul,ip_comm (ann _ _),← adjoint,cut_adjoint,
    cre_wedge_r hw,ip_smul,cre_wedge_l, ← mul_assoc, ← pow_add,
    (show Even (l+l) from ⟨l,rfl⟩).neg_one_pow,one_mul]

lemma mixed_cre (y x : State ι) (i : ι) :
    (mixedMap y x).comp (c i) = mixedMap (ann i y) x := by
  apply LinearMap.ext
  intro u
  change rightCut (rightCut (cre i u) y) x = _
  rw [cut_cre]
  rfl

lemma mixed_order (l : ℕ) (y x : State ι) :
    dot l (mixedMap y x) (mixedMap y x) = ordered l y y x x := by
  induction l generalizing y with
  | zero => rw [dot,mixed_apply,cut_vac,ordered_diag]; rfl
  | succ l ih => simp only [dot,mixed_cre,ih,ordered]

lemma pull_all (hy : Degree (k+1) y) (x : State ι) :
    ∑ i, a i (rightCut (ann i y) x) =
      (((-1:ℝ)^k)*((k:ℝ)+1)) • rightCut y x := by
  apply ext_ip
  intro z
  have step (i : ι) : ip (a i (rightCut (ann i y) x)) z =
      (-1:ℝ)^k * ip (wedge (cre i (ann i y)) z) x := by
    change ip (ann i _) z = _
    rw [ip_comm,← adjoint,cut_adjoint,cre_wedge_r (ann_deg hy i),ip_smul,cre_wedge_l]
  rw [ip_comm,ip_sum,ip_comm z,ip_smul,ip_comm (rightCut _ _),cut_adjoint]
  simp only [step,← mul_sum,← ip_sum,← wedge_lsum,number hy,wedge_singleL,ip_smul]
  push_cast
  ring

lemma mixed_down (hy : Degree (l+(k+1)) y) (hw : Degree l w) (x : State ι) :
    down (mixedMap y x) w = (((-1:ℝ)^(l+k))*((k:ℝ)+1)) • mixedMap y x w := by
  have e (i : ι) : a i (mixedMap y x (c i w)) =
      ((-1:ℝ)^l) • a i (rightCut (ann i (rightCut w y)) x) := by
    change a i (rightCut (rightCut (cre i w) y) x) = _
    rw [cut_ann_right hw]
    change a i (testMap x (((-1:ℝ)^l) • _)) = _
    rw [map_smul,map_smul]
    rfl
  simp only [down_apply,e,← smul_sum,pull_all (rightCut_degree hw hy),mul_smul,
    pow_add]
  rfl

end
end B26.Color.Ladder

/-! Positive coefficients of the simultaneous contraction moments. -/
namespace B26.Color.Ladder
open Finset B26.Fock
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι]
variable {p q r i j k : ℕ} {f g : Kernel ι} {w : State ι}

lemma eigen_strict (r : ℕ) : StrictMono (eigenvalue r) := by
  intro i j hij
  have h : (i:ℝ) < j := by exact_mod_cast hij
  unfold eigenvalue
  exact mul_lt_mul h (by linarith) (by positivity) (by positivity)

lemma dot_selfadj (q : ℕ) (f g : Kernel ι) :
    dot q (up (down f)) g = dot q (up (down g)) f := by
  cases q with
  | zero =>
    have eq (h : Kernel ι) : up h vacuum = 0 := by simp [up_apply,vac_drop vac_deg]
    simp [dot,eq,ip]
  | succ q => rw [dot_adj,dot_adj,dot_comm q]

lemma dot_eigen {u : ℝ} (he : Eigen q u f) (g : Kernel ι) :
    dot q (up (down f)) g = u * dot q f g := by
  rw [← dot_scale]
  exact dot_congr (fun _ ht => he ht) g

lemma orthogonal (hi : Eigen q (eigenvalue r i) f)
    (hj : Eigen q (eigenvalue r j) g) (hne : i ≠ j) : dot q f g = 0 := by
  have h := dot_selfadj q f g
  rw [dot_eigen hi,dot_eigen hj,dot_comm q g] at h
  exact (mul_eq_zero.mp (show (eigenvalue r i - eigenvalue r j) * dot q f g = 0 by
    rw [sub_mul,h,sub_self])).resolve_left
      (sub_ne_zero.mpr ((eigen_strict r).injective.ne hne))

lemma diagonal_sum {t : ℕ → Kernel ι}
    (ht : ∀ j ∈ range (q+1), Maps q p (t j) ∧ Eigen q (eigenvalue r j) (t j))
    (hi : i ∈ range (q+1)) :
    dot q (t i) (∑ j ∈ range (q+1), t j) = dot q (t i) (t i) := by
  rw [dot_comm,dot_sum,sum_eq_single_of_mem i hi]
  exact fun j hj h => orthogonal (ht j hj).2 (ht i hi).2 h

def iterate : ℕ → Kernel ι → Kernel ι
  | 0, f => f
  | k+1, f => down (iterate k f)

lemma iterate_sum (s : Finset ℕ) (t : ℕ → Kernel ι) (k : ℕ) :
    iterate k (∑ i ∈ s,t i) = ∑ i ∈ s,iterate k (t i) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [iterate,ih,down_sum]

lemma eigen_down {t : ℝ} (h : Maps (q+1) (p+1) f) (he : Eigen (q+1) t f)
    (hd : Fintype.card ι = q+p+r) :
    Eigen q (t-r) (down f) := by
  intro u hu
  have h0 : down (up (down f)) u = t • down f u := by
    rw [down_apply,down_apply,smul_sum]
    refine sum_congr rfl fun i _ => ?_
    have hx : Degree (q+1) (c i u) := cre_deg hu i
    rw [he hx,map_smul]
  rw [commutator h.downward hd hu] at h0
  rw [sub_smul,eq_sub_iff_add_eq,add_comm]
  exact h0

lemma down_eigen (h : Maps q p f) (he : Eigen q (eigenvalue r i) f)
    (hpq : q ≤ p) (hd : Fintype.card ι = q+p+r) (hk : k ≤ q) :
    Maps (q-k) (p-k) (iterate k f) ∧
      Eigen (q-k) (eigenvalue r i-eigenvalue r k) (iterate k f) := by
  induction k with
  | zero => simpa [iterate,show eigenvalue r 0 = 0 by simp [eigenvalue]] using And.intro h he
  | succ k ih =>
    obtain ⟨hm,he'⟩ := ih (by omega)
    rw [show q-k=q-(k+1)+1 by omega,show p-k=p-(k+1)+1 by omega] at hm
    rw [show q-k=q-(k+1)+1 by omega] at he'
    have hd' : Fintype.card ι = q-(k+1)+(p-(k+1))+(r+2*k+2) := by omega
    have hh := eigen_down hm he' hd'
    have ha : eigenvalue r i-eigenvalue r k-↑(r+2*k+2:ℕ) =
        eigenvalue r i-eigenvalue r (k+1) := by
      unfold eigenvalue
      push_cast
      ring
    rw [ha] at hh
    exact ⟨hm.downward,hh⟩

def spectralCoeff (r i : ℕ) : ℕ → ℝ
  | 0 => 1
  | k+1 => (eigenvalue r i-eigenvalue r k)*spectralCoeff r i k

lemma moment_eigen (h : Maps q p f) (he : Eigen q (eigenvalue r i) f)
    (hpq : q ≤ p) (hd : Fintype.card ι = q+p+r) (hk : k ≤ q) (g : Kernel ι) :
    (q.factorial:ℝ) * dot (q-k) (iterate k f) (iterate k g) =
      ((q-k).factorial:ℝ) * spectralCoeff r i k * dot q f g := by
  induction k with
  | zero => simp [spectralCoeff,iterate]
  | succ k ih =>
    have hq : q-k = q-(k+1)+1 := by omega
    have h1 := ih (by omega)
    have h2 := (down_eigen h he hpq hd (show k ≤ q by omega)).2
    rw [hq] at h2
    have h3 := dot_eigen h2 (iterate k g)
    rw [dot_adj] at h3
    rw [hq,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at h1
    simp only [iterate,spectralCoeff]
    apply mul_left_cancel₀ (show (↑(q-(k+1):ℕ):ℝ)+1 ≠ 0 by positivity)
    linear_combination (q.factorial:ℝ)*h3 + (eigenvalue r i-eigenvalue r k)*h1

theorem moment_weights (h : Maps q p f) (hpq : q ≤ p) (hd : Fintype.card ι = q+p+r) :
    ∃ Q : ℕ → ℝ, (∀ i, 0 ≤ Q i) ∧ ∀ k ≤ q,
      dot (q-k) (iterate k f) (iterate k f) =
        ((q-k).factorial:ℝ) * ∑ i ∈ range (q+1), spectralCoeff r i k * Q i := by
  obtain ⟨v,hv,ev⟩ := modes h hpq hd
  refine ⟨fun i => dot q (v i) (v i) / q.factorial,
    fun i => div_nonneg (dot_nonneg ..) (by positivity),?_⟩
  intro k hk
  conv_lhs => lhs; rw [hv,iterate_sum]
  rw [dot_sum,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have e := moment_eigen (ev i hi).1 (ev i hi).2 hpq hd hk f
  have e' : dot q (v i) f = dot q (v i) (v i) := by rw [hv]; exact diagonal_sum ev hi
  rw [e'] at e
  rw [← mul_assoc, ← mul_div_assoc, eq_div_iff (by positivity), mul_comm]
  exact e

end
end B26.Color.Ladder

/-! From the successive eigenvalue differences to binomial coefficients. -/
namespace B26.Color.Ladder
open Finset
noncomputable section

def pairCoeff (r i k : ℕ) : ℝ := (i.choose k:ℝ) * (r+i+k).choose k

lemma spectral_binomial (r i k : ℕ) :
    spectralCoeff r i k = (k.factorial:ℝ)^2 * pairCoeff r i k := by
  induction k with
  | zero => simp [spectralCoeff,pairCoeff]
  | succ k ih =>
    rw [spectralCoeff,ih]
    by_cases hi : i < k
    · simp [pairCoeff,Nat.choose_eq_zero_of_lt hi,Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_lt hi)]
    have h1 : (i.choose (k+1):ℝ) * ((k:ℝ)+1) = (i.choose k:ℝ) * ((i:ℝ)-k) := by
      have he := congrArg (fun n : ℕ => (n:ℝ)) (Nat.choose_succ_right_eq i k)
      simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub (le_of_not_gt hi)] using he
    have h2 : ((r+i+(k+1)).choose (k+1):ℝ)*((k:ℝ)+1) =
        ((r:ℝ)+i+k+1) * (r+i+k).choose k := by
      rw [← Nat.add_assoc (r+i) k 1]
      exact_mod_cast (Nat.add_one_mul_choose_eq (r+i+k) k).symm
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    unfold pairCoeff eigenvalue
    linear_combination
      -((k.factorial:ℝ)^2 * ((r:ℝ)+i+k+1) * (r+i+k).choose k) * h1 -
      ((k.factorial:ℝ)^2 * (i.choose (k+1):ℝ) * ((k:ℝ)+1)) * h2

lemma signed_step (i : ℕ) (f : ℕ → ℝ) :
    (∑ k ∈ range (i+1+1), (-1:ℝ)^k * (i+1).choose k * f k) =
    ∑ k ∈ range (i+1), (-1:ℝ)^k * i.choose k * (f k - f (k+1)) := by
  rw [sum_range_succ']
  simp only [Nat.choose_succ_succ',Nat.cast_add,pow_succ,Nat.choose_zero_right,Nat.cast_one,
    pow_zero,one_mul,mul_sub,sum_sub_distrib]
  have e : (∑ k ∈ range (i+1), (-1:ℝ)^k * i.choose k * f k) =
      (∑ k ∈ range (i+1), (-1:ℝ)^(k+1) * i.choose (k+1) * f (k+1)) + f 0 := by
    have h := sum_range_succ' (fun k => (-1:ℝ)^k * i.choose k * f k) (i+1)
    rw [sum_range_succ] at h
    simpa using h
  rw [e,add_sub_right_comm]
  congr 1
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  rw [pow_succ]
  ring

lemma signed_choose (i t u : ℕ) :
    (∑ k ∈ range (i+1), (-1:ℝ)^k * i.choose k * (t+k).choose (i+u)) =
      (-1:ℝ)^i * t.choose u := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [signed_step i (fun k => ((t+k).choose (i+1+u):ℝ))]
    simp only [show i+1+u = i+u+1 by omega,← Nat.add_assoc t _ 1,
      Nat.choose_succ_succ',Nat.cast_add,show ∀ x z : ℝ, x - (z+x) = -z by intros; ring,mul_neg,sum_neg_distrib,ih]
    rw [pow_succ]
    ring

lemma signed_pair (r q i : ℕ) (hi : i ≤ q) :
    (∑ k ∈ range (q+1), (-1:ℝ)^k * pairCoeff r i k) =
      (-1:ℝ)^i * (r+i).choose i := by
  refine Eq.trans (sum_subset (f:=fun k => (-1:ℝ)^k * pairCoeff r i k)
      (range_mono (Nat.succ_le_succ hi)) ?_).symm ?_
  · intro k _ hk
    have hu : i < k := by simp at hk; omega
    simp [pairCoeff,Nat.choose_eq_zero_of_lt hu]
  rw [Nat.add_comm r i,Nat.choose_symm_add]
  refine Eq.trans ?_ (signed_choose i (i+r) r)
  refine sum_congr rfl fun k _ => ?_
  rw [pairCoeff,Nat.add_comm r i, ← Nat.choose_symm_add (a:=i+r) (b:=k), mul_assoc]

end
end B26.Color.Ladder

/-! Simultaneous positive expansion of all mixed traces for two arbitrary forms. -/
namespace B26.Color.Ladder
open Finset B26.Fock
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι]
variable {p q r k : ℕ} {x y : State ι}

lemma iterated_mixed (hy : Degree q y) (x : State ι) (hk : k ≤ q) :
    ∃ b : ℝ, b ^ 2 = (k.factorial:ℝ)^2 ∧
      ∀ ⦃u⦄, Degree (q-k) u → iterate k (mixedMap y x) u = b • mixedMap y x u := by
  induction k with
  | zero => exact ⟨1, by simp,fun _ _ => (one_smul ℝ _).symm⟩
  | succ k ih =>
    obtain ⟨b,hb,h⟩ := ih (by omega)
    let l := q-(k+1)
    have hq : q = l+(k+1) := by unfold l; omega
    rw [show q-k=l+1 by unfold l; omega] at h
    have hy' : Degree (l+(k+1)) y := hq ▸ hy
    refine ⟨b * ((-1:ℝ)^(l+k) * ((k:ℝ)+1)),?_,?_⟩
    · rw [mul_pow,mul_pow,hb,← pow_mul,Nat.mul_comm _ 2,pow_mul]
      rw [show (-1:ℝ)^2 = 1 by norm_num,one_pow,Nat.factorial_succ]
      push_cast
      ring
    intro u hu
    change Degree l u at hu
    have e : iterate (k+1) (mixedMap y x) u = b • down (mixedMap y x) u := by
      rw [iterate,down_apply,down_apply,smul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [h (show Degree (l+1) (c j u) from cre_deg hu j),map_smul]
    simp only [e,mixed_down hy' hu,mul_smul]

lemma iterated_dot (hy : Degree q y) (x : State ι) (hk : k ≤ q) :
    dot (q-k) (iterate k (mixedMap y x)) (iterate k (mixedMap y x)) =
      (k.factorial:ℝ)^2 * ordered (q-k) y y x x := by
  obtain ⟨b,hb,h⟩ := iterated_mixed hy x hk
  have e (t : Kernel ι) :
      dot (q-k) (iterate k (mixedMap y x)) t = b * dot (q-k) (mixedMap y x) t := by
    rw [← dot_scale]
    exact dot_congr (fun _ hu => h hu) _
  rw [e, dot_comm, e, mixed_order, ← mul_assoc, ← pow_two, hb]

def traceMoment (q k : ℕ) (y x : State ι) : ℝ :=
  ordered (q-k) y y x x / (q-k).factorial

theorem positive_expansion (hy : Degree q y) (hx : Degree p x)
    (hpq : q ≤ p) (hd : Fintype.card ι = q+p+r) :
    ∃ Q : ℕ → ℝ, (∀ i, 0 ≤ Q i) ∧ ∀ k ≤ q,
      traceMoment q k y x = ∑ i ∈ range (q+1), pairCoeff r i k * Q i := by
  obtain ⟨Q,hQ,mom⟩ := moment_weights (mixed_degree hy hx) hpq hd
  refine ⟨Q,hQ,?_⟩
  intro k hk
  have h := mom k hk
  rw [iterated_dot hy x hk] at h
  simp only [spectral_binomial,mul_assoc,← mul_sum] at h
  unfold traceMoment
  rw [div_eq_iff (by positivity),mul_comm]
  apply mul_left_cancel₀ (show (k.factorial:ℝ)^2 ≠ 0 by positivity)
  rw [h, mul_left_comm]

lemma trace_wedge (hy : Degree q y) (x : State ι) :
    Fock.sq (wedge y x) =
      ∑ k ∈ range (q+1), (-1:ℝ)^k * traceMoment q k y x := by
  rw [alternating_all hy,← sum_range_reflect (fun k => (-1:ℝ)^k * traceMoment q k y x)]
  refine sum_congr rfl fun l hl => ?_
  rw [Nat.add_sub_cancel,traceMoment,Nat.sub_sub_self (mem_range_succ_iff.mp hl)]
  ring

theorem spectral (hy : Degree q y) (hx : Degree p x)
    (hpq : q ≤ p) (hd : Fintype.card ι = q+p+r) :
    ∃ Q : ℕ → ℝ, (∀ i, 0 ≤ Q i) ∧
      (∑ i ∈ range (q+1), Q i) = Fock.sq y * Fock.sq x ∧
      (∀ k ≤ q, traceMoment q k y x = ∑ i ∈ range (q+1), pairCoeff r i k * Q i) ∧
      Fock.sq (wedge y x) = ∑ i ∈ range (q+1), (-1:ℝ)^i * (r+i).choose i * Q i := by
  obtain ⟨Q,hQ,mom⟩ := positive_expansion hy hx hpq hd
  refine ⟨Q,hQ,?_,mom,?_⟩
  · have e := mom 0 (Nat.zero_le _)
    simp only [traceMoment,Nat.sub_zero,ordered_full hy,pairCoeff,Nat.choose_zero_right,
      Nat.cast_one,one_mul] at e
    rw [← e,div_eq_iff (by positivity)]
    ring
  rw [trace_wedge hy x]
  refine Eq.trans (b:=∑ k ∈ range (q+1), ∑ i ∈ range (q+1),
    (-1:ℝ)^k * pairCoeff r i k * Q i) ?_ ?_
  · refine sum_congr rfl fun k hk => ?_
    rw [mom k (mem_range_succ_iff.mp hk),mul_sum]
    simp only [mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [← sum_mul,signed_pair r q i (mem_range_succ_iff.mp hi)]

end
end B26.Color.Ladder
