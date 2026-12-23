import Volume
import Site

/-!
A weighted triple product of even forms is largest on paired forms. Among all maximizing
triples take one with the largest trace. The reflection inequality makes its matrices
Hermitian, before and after a quarter turn of any pair, so every unpaired coefficient is zero.
-/
namespace B26.Fock
open Finset B26.Reflect Matrix
open scoped ComplexConjugate ComplexOrder
noncomputable section
variable {κ ι : Type*} [LinearOrder κ] [LinearOrder ι] [Fintype κ] [Fintype ι]

def evenUnit (ι : Type*) [Fintype ι] : Set (State ι) := {x | Parity 0 x ∧ sq x = 1}

abbrev Forms (ι : Type*) := State ι × State ι × State ι

def evenForms (ι : Type*) [Fintype ι] : Set (Forms ι) :=
  evenUnit ι ×ˢ evenUnit ι ×ˢ evenUnit ι

omit [LinearOrder ι] in
lemma compact_even : IsCompact (evenUnit ι) := by
  refine (isCompact_closedBall (0 : State ι) 1).of_isClosed_subset ?_ ?_
  · have hc : IsClosed {x : State ι | Parity 0 x} := by
      have : {x : State ι | Parity 0 x} =
          ⋂ s : Finset ι, {x | s.card % 2 ≠ 0 % 2 → x s = 0} := by
        ext x; simp [Parity]
      rw [this]
      refine isClosed_iInter fun s => ?_
      by_cases hs : s.card % 2 = 0 % 2
      · simp [hs]
      · simpa only [hs,ne_eq,not_false_eq_true,true_implies] using
          (isClosed_eq (continuous_apply s : Continuous (fun x : State ι => x s))
            (continuous_const (y := (0:ℂ))))
    exact hc.inter (isClosed_eq continuous_sq continuous_const)
  · intro x hx
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
    intro s
    have hs := single_le_sum (s := univ) (f := fun t => ‖x t‖^2)
      (fun _ _ => sq_nonneg _) (mem_univ s)
    rw [← sq_eq,hx.2] at hs
    nlinarith

omit [LinearOrder ι] in
lemma compact_evenForms : IsCompact (evenForms ι) :=
  compact_even.prod (compact_even.prod compact_even)

omit [LinearOrder ι] [Fintype ι] in
lemma continuous_grade (c : ℕ → ℂ) : Continuous (grade (ι := ι) c) :=
  continuous_pi fun s => continuous_const.mul (continuous_apply s)

def value (a b c : ℝ) (v : Forms ι) : ℝ := ‖pairing a b c v.1 v.2.1 v.2.2‖

lemma continuous_value (a b c : ℝ) : Continuous (value (ι := ι) a b c) := by
  have w {f g : Forms ι → State ι} (hf : Continuous f) (hg : Continuous g) :
      Continuous fun v => wedge (f v) (g v) := continuous_product.comp (hf.prodMk hg)
  have g1 : Continuous fun v : Forms ι => grade (fun n => (a:ℂ)^n) v.1 :=
    (continuous_grade _).comp continuous_fst
  have g2 : Continuous fun v : Forms ι => grade (fun n => (b:ℂ)^n) v.2.1 :=
    (continuous_grade _).comp (continuous_fst.comp continuous_snd)
  have g3 : Continuous fun v : Forms ι => grade (fun n => (c:ℂ)^n) v.2.2 :=
    (continuous_grade _).comp (continuous_snd.comp continuous_snd)
  exact (continuous_pi_iff.mp (w g1 (w g2 g3)) univ).norm

/-! ## Reflection of forms -/

namespace UpDown
variable (U : UpDown κ ι)

omit [Fintype κ] [Fintype ι] in
lemma mat_zero {p r : ℕ} {x : State ι} (hx : Parity p x) {A B : Finset κ}
    (h : (A.card+B.card) % 2 ≠ p % 2) : U.mat r x A B = 0 := by
  rw [mat,hx _ (by rwa [U.card_join]),mul_zero]

def side (A : Finset κ) : ℤˣ := if A.card % 2 = 0 then 1 else -1

omit [Fintype κ] [LinearOrder κ] in
lemma side_ne {A B : Finset κ} : side A ≠ side B ↔ A.card % 2 ≠ B.card % 2 := by
  unfold side
  have h1 : (1 : ℤˣ) ≠ -1 := by decide
  rcases Nat.mod_two_eq_zero_or_one A.card with h|h <;>
    rcases Nat.mod_two_eq_zero_or_one B.card with h'|h' <;> simp [h,h',h1,h1.symm]

omit [Fintype ι] in
/-- A positive matrix whose square is block diagonal gives an even form. -/
lemma root_even {K : Matrix (Finset κ) (Finset κ) ℂ} {Q : Matrix (Finset κ) (Finset κ) ℂ}
    (h : (K * Kᴴ) * (K * Kᴴ) = Q) (hQ : ∀ A B, side A ≠ side B → Q A B = 0) :
    Parity 0 (U.form (K * Kᴴ)) := by
  intro s hs
  obtain ⟨⟨A,B⟩,rfl⟩ := U.parts.surjective s
  change (U.join A B).card % 2 ≠ 0 % 2 at hs
  rw [U.card_join] at hs
  change U.form _ (U.join A B) = 0
  rw [U.form_join,root_block (posSemidef_self_mul_conjTranspose K) h side hQ A B
    (side_ne.mpr (by omega)),mul_zero]

lemma form_unit {P : Matrix (Finset κ) (Finset κ) ℂ} : sq (U.form P) = hs P := by
  rw [← U.hs_mat 0,U.mat_form]

lemma left_even {p r : ℕ} {x : State ι} (hx : Parity p x) (hx1 : sq x = 1)
    {K : Matrix (Finset κ) (Finset κ) ℂ}
    (h : (K * Kᴴ) * (K * Kᴴ) = U.mat r x * (U.mat r x)ᴴ) :
    U.form (K * Kᴴ) ∈ evenUnit ι := by
  refine ⟨U.root_even h fun A B hAB => ?_,?_⟩
  · rw [side_ne] at hAB
    rw [Matrix.mul_apply]
    refine sum_eq_zero fun C _ => ?_
    rw [conjTranspose_apply]
    by_cases e : (A.card+C.card) % 2 = p % 2
    · rw [U.mat_zero hx (A := B) (by omega),star_zero,mul_zero]
    · rw [U.mat_zero hx e,zero_mul]
  · rw [form_unit,hs_left h,U.hs_mat,hx1]

lemma right_even {p r : ℕ} {x : State ι} (hx : Parity p x) (hx1 : sq x = 1)
    {L : Matrix (Finset κ) (Finset κ) ℂ}
    (h : (L * Lᴴ) * (L * Lᴴ) = (U.mat r x)ᴴ * U.mat r x) :
    U.form (L * Lᴴ) ∈ evenUnit ι := by
  refine ⟨U.root_even h fun A B hAB => ?_,?_⟩
  · rw [side_ne] at hAB
    rw [Matrix.mul_apply]
    refine sum_eq_zero fun C _ => ?_
    rw [conjTranspose_apply]
    by_cases e : (C.card+A.card) % 2 = p % 2
    · rw [U.mat_zero hx (B := B) (by omega),mul_zero]
    · rw [U.mat_zero hx e,star_zero,zero_mul]
  · rw [form_unit,hs_right h,U.hs_mat,hx1]

lemma pairing_form (a b c : ℝ) {X Y Z : Matrix (Finset κ) (Finset κ) ℂ}
    (hX : U.form X ∈ evenUnit ι) (hY : U.form Y ∈ evenUnit ι) (hZ : U.form Z ∈ evenUnit ι) :
    value a b c (U.form X,U.form Y,U.form Z) = ‖kern a b c X Y Z‖ := by
  rw [value,U.pairing_eq a b c (by norm_num) hX.1 hY.1 hZ.1,U.mat_form,U.mat_form,U.mat_form,
    norm_mul,norm_common,one_mul]

/-- Any triple of definite parities is bounded by two triples of even forms. -/
theorem reflect_forms (a b c : ℝ) {p q r : ℕ} (hr : (p+q+r) % 2 = 0) {x y z : State ι}
    (hx : Parity p x) (hy : Parity q y) (hz : Parity r z)
    (hx1 : sq x = 1) (hy1 : sq y = 1) (hz1 : sq z = 1) :
    ∃ K₁ K₂ K₃ L₁ L₂ L₃ : Matrix (Finset κ) (Finset κ) ℂ,
      U.mat p x = K₁ * L₁ᴴ ∧ U.mat r y = K₂ * L₂ᴴ ∧ U.mat 0 z = K₃ * L₃ᴴ ∧
      (U.form (K₁ * K₁ᴴ),U.form (K₂ * K₂ᴴ),U.form (K₃ * K₃ᴴ)) ∈ evenForms ι ∧
      (U.form (L₁ * L₁ᴴ),U.form (L₂ * L₂ᴴ),U.form (L₃ * L₃ᴴ)) ∈ evenForms ι ∧
      ‖pairing a b c x y z‖^2 ≤
        value a b c (U.form (K₁ * K₁ᴴ),U.form (K₂ * K₂ᴴ),U.form (K₃ * K₃ᴴ)) *
        value a b c (U.form (L₁ * L₁ᴴ),U.form (L₂ * L₂ᴴ),U.form (L₃ * L₃ᴴ)) := by
  obtain ⟨K₁,L₁,h1,k1,l1⟩ := exists_factor (U.mat p x)
  obtain ⟨K₂,L₂,h2,k2,l2⟩ := exists_factor (U.mat r y)
  obtain ⟨K₃,L₃,h3,k3,l3⟩ := exists_factor (U.mat 0 z)
  have a1 := U.left_even hx hx1 k1
  have a2 := U.left_even hy hy1 k2
  have a3 := U.left_even hz hz1 k3
  have b1 := U.right_even hx hx1 l1
  have b2 := U.right_even hy hy1 l2
  have b3 := U.right_even hz hz1 l3
  refine ⟨K₁,K₂,K₃,L₁,L₂,L₃,h1,h2,h3,⟨a1,a2,a3⟩,⟨b1,b2,b3⟩,?_⟩
  rw [U.pairing_form a b c a1 a2 a3,U.pairing_form a b c b1 b2 b3,
    U.pairing_eq a b c hr hx hy hz,norm_mul,norm_common,one_mul,h1,h2,h3]
  exact reflect ..

/-! ## The maximizing triple -/

def trace (x : State ι) : ℝ := (U.mat 0 x).trace.re

def total (v : Forms ι) : ℝ := U.trace v.1 + U.trace v.2.1 + U.trace v.2.2

omit [Fintype ι] in
lemma trace_form (X : Matrix (Finset κ) (Finset κ) ℂ) : U.trace (U.form X) = X.trace.re := by
  rw [trace,U.mat_form]

omit [Fintype ι] in
lemma continuous_trace : Continuous U.trace := by
  have : U.trace = fun x : State ι =>
      ∑ A : Finset κ, (twist 0 A.card * x (U.join A A)).re := by
    funext x; simp [trace,Matrix.trace,mat]
  rw [this]
  exact continuous_finsetSum _ fun A _ =>
    Complex.continuous_re.comp (continuous_const.mul (continuous_apply _))

omit [Fintype ι] in
lemma continuous_total : Continuous U.total :=
  ((U.continuous_trace.comp continuous_fst).add
    (U.continuous_trace.comp (continuous_fst.comp continuous_snd))).add
    (U.continuous_trace.comp (continuous_snd.comp continuous_snd))

structure Best (a b c S : ℝ) (v : Forms ι) : Prop where
  mem : v ∈ evenForms ι
  val : value a b c v = S
  top : ∀ w ∈ evenForms ι, value a b c w ≤ S
  tr : ∀ w ∈ evenForms ι, value a b c w = S → U.total w ≤ U.total v

lemma exists_best (a b c : ℝ) (h : (evenForms ι).Nonempty) : ∃ S v, U.Best a b c S v := by
  obtain ⟨v,hv,hm⟩ := compact_evenForms.exists_isMaxOn h (continuous_value a b c).continuousOn
  have hc : IsCompact (evenForms ι ∩ {w | value a b c w = value a b c v}) :=
    compact_evenForms.inter_right (isClosed_eq (continuous_value a b c) continuous_const)
  obtain ⟨w,hw,ht⟩ := hc.exists_isMaxOn ⟨v,hv,rfl⟩ U.continuous_total.continuousOn
  exact ⟨_,w,hw.1,hw.2,fun u hu => isMaxOn_iff.mp hm u hu,
    fun u hu he => isMaxOn_iff.mp ht u ⟨hu,he⟩⟩

variable {U} {a b c S : ℝ}

/-- Both reflections of the best triple are again maximal, and the trace condition forces the
two factors of each matrix to coincide. -/
lemma Best.hermitian {v : Forms ι} (h : U.Best a b c S v) (hS : 0 < S) :
    (U.mat 0 v.1).IsHermitian ∧ (U.mat 0 v.2.1).IsHermitian ∧ (U.mat 0 v.2.2).IsHermitian := by
  obtain ⟨⟨hx,hx1⟩,⟨hy,hy1⟩,⟨hz,hz1⟩⟩ := h.mem
  obtain ⟨K₁,K₂,K₃,L₁,L₂,L₃,h1,h2,h3,hK,hL,hle⟩ :=
    U.reflect_forms a b c (by norm_num) hx hy hz hx1 hy1 hz1
  have e : ‖pairing a b c v.1 v.2.1 v.2.2‖ = S := h.val
  rw [e] at hle
  have kS := h.top _ hK
  have lS := h.top _ hL
  have k0 : 0 ≤ value a b c (U.form (K₁ * K₁ᴴ),U.form (K₂ * K₂ᴴ),U.form (K₃ * K₃ᴴ)) :=
    norm_nonneg _
  have l0 : 0 ≤ value a b c (U.form (L₁ * L₁ᴴ),U.form (L₂ * L₂ᴴ),U.form (L₃ * L₃ᴴ)) :=
    norm_nonneg _
  have kE := le_antisymm kS (by nlinarith)
  have lE := le_antisymm lS (by nlinarith)
  have t1 := h.tr _ hK kE
  have t2 := h.tr _ hL lE
  simp only [total,trace_form] at t1 t2
  have d1 := hs_sub K₁ L₁
  have d2 := hs_sub K₂ L₂
  have d3 := hs_sub K₃ L₃
  rw [← h1] at d1
  rw [← h2] at d2
  rw [← h3] at d3
  have n1 := hs_nn (K₁ - L₁)
  have n2 := hs_nn (K₂ - L₂)
  have n3 := hs_nn (K₃ - L₃)
  simp only [trace] at t1 t2
  have z1 := sub_eq_zero.mp (hs_eq_zero (X := K₁ - L₁) (by linarith))
  have z2 := sub_eq_zero.mp (hs_eq_zero (X := K₂ - L₂) (by linarith))
  have z3 := sub_eq_zero.mp (hs_eq_zero (X := K₃ - L₃) (by linarith))
  rw [h1,h2,h3,z1,z2,z3]
  exact ⟨gram_herm _,gram_herm _,gram_herm _⟩

variable (U)

omit [Fintype κ] in
lemma turn_unit (k : κ) {x : State ι} (hx : x ∈ evenUnit ι) :
    turn (U.up k) (U.down k) x ∈ evenUnit ι := by
  refine ⟨fun s hs => turn_zero fun t ht => hx.1 t (by rwa [ht]),?_⟩
  rw [turn_sq (U.ne k k),hx.2]

omit [Fintype ι] in
lemma turn_trace (k : κ) (x : State ι) : U.trace (turn (U.up k) (U.down k) x) = U.trace x := by
  simp only [trace,Matrix.trace,Matrix.diag_apply,mat]
  congr 1
  refine sum_congr rfl fun A _ => ?_
  rw [turn_same (U.ne k k) x (by simp)]

omit [Fintype κ] in
lemma turn_value (k : κ) (a b c : ℝ) (v : Forms ι) :
    value a b c (turn (U.up k) (U.down k) v.1,turn (U.up k) (U.down k) v.2.1,
      turn (U.up k) (U.down k) v.2.2) = value a b c v := by
  simp only [value,pairing,top,← turn_grade]
  rw [← turn_wedge (U.ne k k),← turn_wedge (U.ne k k),turn_same (U.ne k k) _ (by simp)]

variable {U}

lemma Best.turn {v : Forms ι} (h : U.Best a b c S v) (k : κ) :
    U.Best a b c S (turn (U.up k) (U.down k) v.1,turn (U.up k) (U.down k) v.2.1,
      turn (U.up k) (U.down k) v.2.2) where
  mem := ⟨U.turn_unit k h.mem.1,U.turn_unit k h.mem.2.1,U.turn_unit k h.mem.2.2⟩
  val := (U.turn_value k a b c v).trans h.val
  top := h.top
  tr w hw he := by
    simp only [total,turn_trace]
    exact h.tr w hw he

variable (U)

omit [Fintype ι] in
/-- A form whose matrix is Hermitian before and after each quarter turn is paired. -/
lemma paired_of_hermitian {x : State ι} (hx : Parity 0 x) (h : (U.mat 0 x).IsHermitian)
    (h' : ∀ k, (U.mat 0 (turn (U.up k) (U.down k) x)).IsHermitian) {A B : Finset κ}
    (hAB : A ≠ B) : x (U.join A B) = 0 := by
  have q0 (n : ℕ) : quarter n ≠ 0 := fun e => by simpa [e] using norm_quarter n
  have flip (A B : Finset κ) (h0 : x (U.join A B) = 0) : x (U.join B A) = 0 := by
    have := h.apply B A
    simp only [mat,h0,mul_zero,star_zero,twist_zero] at this
    exact (mul_eq_zero.mp this.symm).resolve_left (q0 _)
  have main (A B : Finset κ) (k : κ) (hA : k ∈ A) (hB : k ∉ B) : x (U.join A B) = 0 := by
    by_cases hp : (A.card+B.card) % 2 = 0 % 2
    swap
    · exact hx _ (by rwa [U.card_join])
    have hA' : k ∉ A.erase k := by simp
    have hB' : k ∈ insert k B := by simp
    have e1 : (U.join (A.erase k) (insert k B)).erase (U.down k) = U.join (A.erase k) B := by
      rw [U.ext_iff']
      simp only [mem_erase,up_mem,down_mem,mem_insert,EmbeddingLike.apply_eq_iff_eq,ne_eq,
        U.ne,not_false_eq_true,true_and,implies_true]
      intro j
      by_cases hj : j = k <;> simp [hj,hB]
    have e2 : insert (U.up k) (U.join (A.erase k) B) = U.join A B := by
      rw [U.ext_iff']
      simp only [mem_insert,mem_erase,up_mem,down_mem,EmbeddingLike.apply_eq_iff_eq,
        (U.ne _ _).symm,false_or,implies_true,and_true]
      intro j
      by_cases hj : j = k <;> simp [hj,hA]
    have e3 : (U.join (insert k B) (A.erase k)).erase (U.up k) = U.join B (A.erase k) := by
      rw [U.ext_iff']
      simp only [mem_erase,up_mem,down_mem,mem_insert,EmbeddingLike.apply_eq_iff_eq,ne_eq,
        (U.ne _ _).symm,not_false_eq_true,true_and,implies_true,and_true]
      intro j
      by_cases hj : j = k <;> simp [hj,hB]
    have e4 : insert (U.down k) (U.join B (A.erase k)) = U.join B A := by
      rw [U.ext_iff']
      simp only [mem_insert,mem_erase,up_mem,down_mem,EmbeddingLike.apply_eq_iff_eq,
        U.ne,false_or,implies_true,true_and]
      intro j
      by_cases hj : j = k <;> simp [hj,hA]
    have v1 : Fock.turn (U.up k) (U.down k) x (U.join (A.erase k) (insert k B)) =
        (-1:ℂ)^(A.erase k).card * phase k B * phase k A * x (U.join A B) := by
      rw [turn_single (U.ne k k) x (by simp),turnGen_down x (by simp) (by simp),e1,e2,
        phase_down,phase_up,phase_insert,phase_erase]
    have v2 : Fock.turn (U.up k) (U.down k) x (U.join (insert k B) (A.erase k)) =
        -(phase k B * ((-1:ℂ)^B.card * phase k A) * x (U.join B A)) := by
      rw [turn_single (U.ne k k) x (by simp),turnGen_up x (by simp) (by simp),e3,e4,
        phase_down,phase_up,phase_insert,phase_erase]
    have cA : A.card = (A.erase k).card + 1 := (card_erase_add_one hA).symm
    have cB : (insert k B).card = B.card + 1 := card_insert_of_notMem hB
    have g1 := h.apply B A
    have g2 := (h' k).apply (insert k B) (A.erase k)
    simp only [mat,twist_zero] at g1 g2
    rw [v1,v2] at g2
    have cp (i : κ) (s : Finset κ) : star (phase i s) = phase i s := by simp [phase]
    have cn (n : ℕ) : star ((-1:ℂ)^n) = (-1:ℂ)^n := by simp
    simp only [star_mul',cp,cn] at g1 g2
    have pw : (-1:ℂ)^(A.erase k).card = -(-1:ℂ)^B.card := by
      rw [neg_one_mod,neg_one_mod]
      rcases Nat.mod_two_eq_zero_or_one B.card with hb|hb
      · rw [if_neg (by omega),if_pos hb]
      · rw [if_pos (by omega),if_neg (by omega)]; ring
    rw [pw] at g2
    have hu : ((-1:ℂ)^B.card * (-1:ℂ)^B.card) = 1 := by rw [← mul_pow]; simp
    have g3 : star (quarter (insert k B).card) * star (x (U.join A B)) =
        quarter (A.erase k).card * x (U.join B A) := by
      linear_combination (-((-1:ℂ)^B.card * phase k A * phase k B)) * g2 -
        (star (quarter (insert k B).card) * star (x (U.join A B)) -
          quarter (A.erase k).card * x (U.join B A)) *
        ((phase k A * phase k A * (phase k B * phase k B)) * hu +
          (phase k B * phase k B) * phase_sq k A + phase_sq k B)
    have hz : star (x (U.join A B)) = 0 := by
      rcases Nat.mod_two_eq_zero_or_one B.card with hb|hb
      · have c1 : quarter B.card = 1 := if_pos hb
        have c2 : quarter A.card = 1 := if_pos (by omega)
        have c3 : quarter (insert k B).card = Complex.I := if_neg (by omega)
        have c4 : quarter (A.erase k).card = Complex.I := if_neg (by omega)
        rw [c1,c2] at g1
        rw [c3,c4] at g3
        simp only [star_one,one_mul,Complex.star_def,Complex.conj_I] at g1 g3 ⊢
        linear_combination (Complex.I/2) * g3 + (1/2 : ℂ) * g1 +
          ((conj (x (U.join A B)) + x (U.join B A))/2) * Complex.I_mul_I
      · have c1 : quarter B.card = Complex.I := if_neg (by omega)
        have c2 : quarter A.card = Complex.I := if_neg (by omega)
        have c3 : quarter (insert k B).card = 1 := if_pos (by omega)
        have c4 : quarter (A.erase k).card = 1 := if_pos (by omega)
        rw [c1,c2] at g1
        rw [c3,c4] at g3
        simp only [star_one,one_mul,Complex.star_def,Complex.conj_I] at g1 g3 ⊢
        linear_combination (Complex.I/2) * g1 + (1/2 : ℂ) * g3 +
          ((conj (x (U.join A B)) + x (U.join B A))/2) * Complex.I_mul_I
    exact star_eq_zero.mp hz
  have : ∃ k, (k ∈ A ∧ k ∉ B) ∨ (k ∈ B ∧ k ∉ A) := by
    by_contra hn
    push Not at hn
    exact hAB (ext fun k => ⟨fun h => (hn k).1 h,fun h => (hn k).2 h⟩)
  obtain ⟨k,⟨h1,h2⟩|⟨h1,h2⟩⟩ := this
  · exact main A B k h1 h2
  · exact flip B A (main B A k h1 h2)

/-! ## Paired forms -/

/-- On paired forms the tensor sum is bounded by the scalar sum over complementary triples. -/
lemma kern_paired (a b c : ℝ) {X Y Z : Matrix (Finset κ) (Finset κ) ℂ}
    (hX : ∀ A B, A ≠ B → X A B = 0) (hY : ∀ A B, A ≠ B → Y A B = 0) :
    ‖kern a b c X Y Z‖ ≤ triple univ (graded (a^2) fun A => ‖X A A‖)
      (graded (b^2) fun A => ‖Y A A‖) (graded (c^2) fun A => ‖Z A A‖) := by
  have h1 : kern a b c X Y Z = ∑ p : Finset κ × Finset κ,
      ((volume a b c p * volume a b c p : ℝ) : ℂ) *
        (X p.1 p.1 * Y p.2 p.2 * Z (p.1 ∪ p.2)ᶜ (p.1 ∪ p.2)ᶜ) := by
    rw [kern,kernel]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_eq_single p]
    · push_cast; rfl
    · intro q _ hq
      by_cases e : p.1 = q.1
      · have : p.2 ≠ q.2 := fun e' => hq (Prod.ext e e').symm
        rw [hY _ _ this]; ring
      · rw [hX _ _ e]; ring
    · simp
  rw [h1]
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  rw [Fintype.sum_prod_type,triple,powerset_univ]
  refine sum_congr rfl fun s _ => ?_
  have h : (univ \ s).powerset = univ.filter (Disjoint s) := by
    ext t
    simp [subset_sdiff,disjoint_comm]
  rw [h,sum_filter]
  refine sum_congr rfl fun t _ => ?_
  have e : (univ \ s) \ t = (s ∪ t)ᶜ := by ext; simp
  split
  next hd =>
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (mul_self_nonneg _),
      volume_sq a b c (p := (s,t)) hd,norm_mul,norm_mul,e]
    simp only [graded]; ring
  next hd => simp [volume,hd]

omit [LinearOrder κ] in
lemma diag_energy (X : Matrix (Finset κ) (Finset κ) ℂ) :
    energy univ (fun A => ‖X A A‖) ≤ hs X := by
  rw [energy,powerset_univ,hs]
  exact sum_le_sum fun A _ =>
    single_le_sum (f := fun B => ‖X A B‖^2) (fun _ _ => sq_nonneg _) (mem_univ A)

include U in
/-- The largest weighted triple product of unit even forms is at most one. -/
theorem value_le {a b c : ℝ} (hs : SiteBound (a^2) (b^2) (c^2)) {v : Forms ι}
    (hv : v ∈ evenForms ι) : value a b c v ≤ 1 := by
  obtain ⟨S,w,hw⟩ := U.exists_best a b c ⟨v,hv⟩
  refine (hw.top v hv).trans ?_
  by_contra hS
  push Not at hS
  have hpos : 0 < S := by linarith
  obtain ⟨h1,h2,h3⟩ := hw.hermitian hpos
  have ht (k : κ) := (hw.turn k).hermitian hpos
  obtain ⟨⟨hx,hx1⟩,⟨hy,hy1⟩,⟨hz,hz1⟩⟩ := hw.mem
  have dx := fun A B => U.paired_of_hermitian hx h1 (fun k => (ht k).1) (A := A) (B := B)
  have dy := fun A B => U.paired_of_hermitian hy h2 (fun k => (ht k).2.1) (A := A) (B := B)
  have he : S = ‖kern a b c (U.mat 0 w.1) (U.mat 0 w.2.1) (U.mat 0 w.2.2)‖ := by
    rw [← hw.val,value,U.pairing_eq a b c (by norm_num) hx hy hz,norm_mul,norm_common,one_mul]
  have k1 := kern_paired a b c (X := U.mat 0 w.1) (Y := U.mat 0 w.2.1) (Z := U.mat 0 w.2.2)
    (fun A B h => by rw [mat,dx A B h,mul_zero]) (fun A B h => by rw [mat,dy A B h,mul_zero])
  have k2 := graded_bound (sq_nonneg a) (sq_nonneg b) (sq_nonneg c) hs univ
    (fun A => ‖U.mat 0 w.1 A A‖) (fun A => ‖U.mat 0 w.2.1 A A‖) (fun A => ‖U.mat 0 w.2.2 A A‖)
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have one {x : State ι} (h : sq x = 1) : √(energy univ fun A => ‖U.mat 0 x A A‖) ≤ 1 := by
    exact Real.sqrt_le_one.mpr ((diag_energy _).trans_eq (by rw [U.hs_mat,h]))
  have k3 := mul_le_one₀ (mul_le_one₀ (one hx1) (Real.sqrt_nonneg _) (one hy1))
    (Real.sqrt_nonneg _) (one hz1)
  linarith

include U in
/-- The same bound for three forms of any definite parities. -/
theorem pairing_le {a b c : ℝ} (hs : SiteBound (a^2) (b^2) (c^2)) {p q r : ℕ}
    (hr : (p+q+r) % 2 = 0) {x y z : State ι} (hx : Parity p x) (hy : Parity q y)
    (hz : Parity r z) (hx1 : sq x = 1) (hy1 : sq y = 1) (hz1 : sq z = 1) :
    ‖pairing a b c x y z‖ ≤ 1 := by
  obtain ⟨K₁,K₂,K₃,L₁,L₂,L₃,-,-,-,hK,hL,h⟩ := U.reflect_forms a b c hr hx hy hz hx1 hy1 hz1
  have h1 := mul_le_one₀ (U.value_le hs hK) (norm_nonneg _) (U.value_le hs hL)
  have h2 := h.trans h1
  nlinarith [norm_nonneg (pairing a b c x y z)]

end UpDown
end
end B26.Fock
