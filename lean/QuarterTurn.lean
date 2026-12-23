import Dual

/-!
The rotation by a right angle in the plane of two orbitals `u` and `d`. It is
`1 + J + J²`, where `J` moves a particle from `u` to `d` and back with a sign.
Since `J` is a derivation with `J³ = -J`, the rotation respects the exterior product.
-/
namespace B26.Fock
open Finset
noncomputable section
variable {ι : Type*} [LinearOrder ι]

def turnGen (u d : ι) (x : State ι) : State ι := cre d (ann u x) - cre u (ann d x)

def turn (u d : ι) (x : State ι) : State ι :=
  x + turnGen u d x + turnGen u d (turnGen u d x)

variable {u d : ι}

lemma cre_neg' (i : ι) (x : State ι) : cre i (-x) = -cre i x := by
  funext s; by_cases h : i ∈ s <;> simp [cre,h]

lemma ann_neg' (i : ι) (x : State ι) : ann i (-x) = -ann i x := by
  funext s; by_cases h : i ∈ s <;> simp [ann,h]

lemma turnGen_add (x y : State ι) : turnGen u d (x+y) = turnGen u d x + turnGen u d y := by
  simp only [turnGen,ann_add,cre_add]; abel

lemma turnGen_neg (x : State ι) : turnGen u d (-x) = -turnGen u d x := by
  simp only [turnGen,ann_neg',cre_neg']; abel

lemma turnGen_deg {p : ℕ} {x : State ι} (hx : Degree p x) : Degree p (turnGen u d x) := by
  intro s hs
  have h (i j : ι) : cre i (ann j x) s = 0 := by
    by_cases hi : i ∈ s
    · by_cases hj : j ∈ s.erase i
      · simp [cre,ann,hi,hj]
      · have hc := card_pos.mpr ⟨i,hi⟩
        rw [cre,if_pos hi,ann,if_neg hj,hx _ (by
          rw [card_insert_of_notMem hj,card_erase_of_mem hi]; omega)]
        simp
    · simp [cre,hi]
  simp [turnGen,h]

/-- Coefficients with only `d` occupied. -/
lemma turnGen_down (x : State ι) {s : Finset ι} (hd : d ∈ s) (hu : u ∉ s) :
    turnGen u d x s = phase d s * phase u (s.erase d) * x (insert u (s.erase d)) := by
  have h : u ∉ s.erase d := fun h => hu (mem_of_mem_erase h)
  simp [turnGen,cre,ann,hd,hu,mul_assoc]

/-- Coefficients with only `u` occupied. -/
lemma turnGen_up (x : State ι) {s : Finset ι} (hu : u ∈ s) (hd : d ∉ s) :
    turnGen u d x s = -(phase u s * phase d (s.erase u) * x (insert d (s.erase u))) := by
  have h : d ∉ s.erase u := fun h => hd (mem_of_mem_erase h)
  simp [turnGen,cre,ann,hd,hu,mul_assoc]

lemma turnGen_same (hud : u ≠ d) (x : State ι) {s : Finset ι} (h : u ∈ s ↔ d ∈ s) :
    turnGen u d x s = 0 := by
  by_cases hu : u ∈ s
  · have hd := h.mp hu
    simp [turnGen,cre,ann,hu,hd,hud,hud.symm]
  · have hd := mt h.mpr hu
    simp [turnGen,cre,hu,hd]

lemma turnGen_twice (hud : u ≠ d) (x : State ι) (s : Finset ι) :
    turnGen u d (turnGen u d x) s = if (u ∈ s ↔ d ∈ s) then 0 else -x s := by
  split
  next h => exact turnGen_same hud _ h
  next h =>
    by_cases hu : u ∈ s
    · have hd : d ∉ s := fun hd => h ⟨fun _ => hd,fun _ => hu⟩
      have h1 : d ∉ s.erase u := fun h => hd (mem_of_mem_erase h)
      have h2 : u ∉ insert d (s.erase u) := by simp [hud]
      rw [turnGen_up _ hu hd,turnGen_down _ (mem_insert_self ..) h2,erase_insert h1,
        insert_erase hu,phase_insert,phase_erase u s]
      linear_combination (-(phase d (s.erase u) * phase d (s.erase u)) * x s) * phase_sq u s
        - x s * phase_sq d (s.erase u)
    · have hd : d ∈ s := by by_contra hd; exact h ⟨fun h => absurd h hu,fun h => absurd h hd⟩
      have h1 : u ∉ s.erase d := fun h => hu (mem_of_mem_erase h)
      have h2 : d ∉ insert u (s.erase d) := by simp [hud.symm]
      rw [turnGen_down _ hd hu,turnGen_up _ (mem_insert_self ..) h2,erase_insert h1,
        insert_erase hd,phase_insert,phase_erase d s]
      linear_combination (-(phase u (s.erase d) * phase u (s.erase d)) * x s) * phase_sq d s
        - x s * phase_sq u (s.erase d)

lemma turnGen_cube (hud : u ≠ d) (x : State ι) :
    turnGen u d (turnGen u d (turnGen u d x)) = -turnGen u d x := by
  funext s
  rw [turnGen_twice hud,Pi.neg_apply]
  split
  next h => rw [turnGen_same hud _ h,neg_zero]
  next h => rfl

lemma turn_same (hud : u ≠ d) (x : State ι) {s : Finset ι} (h : u ∈ s ↔ d ∈ s) :
    turn u d x s = x s := by
  simp [turn,turnGen_twice hud,turnGen_same hud x h,h]

lemma turn_single (hud : u ≠ d) (x : State ι) {s : Finset ι} (h : ¬(u ∈ s ↔ d ∈ s)) :
    turn u d x s = turnGen u d x s := by
  simp [turn,turnGen_twice hud,h]

lemma turn_deg {p : ℕ} {x : State ι} (hx : Degree p x) : Degree p (turn u d x) := by
  intro s hs
  simp [turn,hx s hs,turnGen_deg hx s hs,turnGen_deg (turnGen_deg hx) s hs]

/-- The coefficient at `s` only depends on coefficients at sets of the same size. -/
lemma turn_zero {x : State ι} {s : Finset ι} (h : ∀ t : Finset ι, t.card = s.card → x t = 0) :
    turn u d x s = 0 := by
  let y : State ι := fun t => if t.card = s.card then x t else 0
  have hg (x y : State ι) (h : ∀ t : Finset ι, t.card = s.card → x t = y t) :
      ∀ t : Finset ι, t.card = s.card → turnGen u d x t = turnGen u d y t := by
    intro t ht
    have h1 (i j : ι) : cre i (ann j x) t = cre i (ann j y) t := by
      by_cases hi : i ∈ t
      · by_cases hj : j ∈ t.erase i
        · simp [cre,ann,hi,hj]
        · have hc := card_pos.mpr ⟨i,hi⟩
          rw [cre,cre,if_pos hi,if_pos hi,ann,ann,if_neg hj,if_neg hj,h _ (by
            rw [card_insert_of_notMem hj,card_erase_of_mem hi]; omega)]
      · simp [cre,hi]
    simp [turnGen,h1]
  have h0 : ∀ t : Finset ι, t.card = s.card → x t = (0 : State ι) t := h
  have hz : turnGen u d (0 : State ι) = 0 := by
    funext t; simp [turnGen,cre,ann]
  have h1 := hg _ _ h0
  rw [hz] at h1
  have h2 := hg _ _ h1
  rw [hz] at h2
  simp [turn,h s rfl,h1 s rfl,h2 s rfl]

/-- Scaling each degree by its own factor commutes with the rotation. -/
def grade (c : ℕ → ℂ) (x : State ι) : State ι := fun s => c s.card * x s

lemma turnGen_grade (c : ℕ → ℂ) (x : State ι) :
    turnGen u d (grade c x) = grade c (turnGen u d x) := by
  funext s
  have h (i j : ι) : cre i (ann j (grade c x)) s = c s.card * cre i (ann j x) s := by
    by_cases hi : i ∈ s
    · by_cases hj : j ∈ s.erase i
      · simp [cre,ann,hi,hj]
      · have hc := card_pos.mpr ⟨i,hi⟩
        have e : (insert j (s.erase i)).card = s.card := by
          rw [card_insert_of_notMem hj,card_erase_of_mem hi]; omega
        rw [cre,cre,if_pos hi,if_pos hi,ann,ann,if_neg hj,if_neg hj,grade,e]
        ring
    · simp [cre,hi]
  simp only [turnGen,grade,Pi.sub_apply,h]; ring

lemma turn_grade (c : ℕ → ℂ) (x : State ι) : turn u d (grade c x) = grade c (turn u d x) := by
  funext s
  simp only [turn,turnGen_grade,Pi.add_apply]
  simp only [grade,Pi.add_apply]; ring

variable [Fintype ι]

omit [LinearOrder ι] in
lemma ip_neg_left (x y : State ι) : ip (-x) y = -ip x y := by
  rw [← neg_one_smul ℝ x,ip_smul]; ring

lemma turnGen_skew (x y : State ι) : ip (turnGen u d x) y = -ip x (turnGen u d y) := by
  have h (i j : ι) : ip (cre i (ann j x)) y = ip x (cre j (ann i y)) := by
    rw [adjoint,ip_comm,← adjoint,ip_comm]
  have h' : ip x (turnGen u d y) = ip x (cre d (ann u y)) - ip x (cre u (ann d y)) := by
    rw [turnGen,ip_comm,sub_eq_add_neg,ip_add,ip_neg_left,ip_comm x,ip_comm x]; ring
  rw [h',turnGen,sub_eq_add_neg,ip_add,ip_neg_left,h,h]
  ring

lemma turn_sq (hud : u ≠ d) (x : State ι) : sq (turn u d x) = sq x := by
  have h1 : ip x (turnGen u d x) = 0 := by
    have := turnGen_skew (u := u) (d := d) x x
    rw [ip_comm] at this; linarith
  have h2 : ip (turnGen u d x) (turnGen u d (turnGen u d x)) = 0 := by
    have := turnGen_skew (u := u) (d := d) (turnGen u d x) (turnGen u d x)
    rw [ip_comm] at this; linarith
  have h3 : ip x (turnGen u d (turnGen u d x)) = -ip (turnGen u d x) (turnGen u d x) := by
    have := turnGen_skew (u := u) (d := d) x (turnGen u d x); linarith
  have h4 : ip (turnGen u d (turnGen u d x)) (turnGen u d (turnGen u d x)) =
      ip (turnGen u d x) (turnGen u d x) := by
    have := turnGen_skew (u := u) (d := d) (turnGen u d x) (turnGen u d (turnGen u d x))
    rw [turnGen_cube hud,ip_comm (turnGen u d x),ip_neg_left] at this
    linarith
  unfold sq turn
  simp only [ip_add]
  rw [ip_comm x,ip_comm (turnGen u d x),ip_comm (turnGen u d (turnGen u d x))]
  simp only [ip_add]
  rw [h4,ip_comm (turnGen u d x) x,ip_comm (turnGen u d (turnGen u d x)) x,
    ip_comm (turnGen u d (turnGen u d x)) (turnGen u d x),h1,h2,h3]
  ring

omit [LinearOrder ι] in
/-- A state is the sum of its parts of fixed degree. -/
lemma sum_parts (x : State ι) :
    x = ∑ p ∈ range (Fintype.card ι+1), fun s => if s.card = p then x s else 0 := by
  funext s
  rw [Finset.sum_apply]
  simp [Nat.lt_succ_of_le (card_le_univ s)]

omit [Fintype ι] in
lemma turnGen_sum {α : Type*} (A : Finset α) (f : α → State ι) :
    turnGen u d (∑ i ∈ A, f i) = ∑ i ∈ A, turnGen u d (f i) := by
  classical
  induction A using Finset.induction_on with
  | empty => funext s; simp [turnGen,cre,ann]
  | insert i A hi ih => rw [sum_insert hi,sum_insert hi,turnGen_add,ih]

lemma turnGen_wedge (x y : State ι) :
    turnGen u d (wedge x y) = wedge (turnGen u d x) y + wedge x (turnGen u d y) := by
  have hdeg {p : ℕ} {x : State ι} (hx : Degree p x) (i j : ι) :
      cre i (ann j (wedge x y)) = wedge (cre i (ann j x)) y + wedge x (cre i (ann j y)) := by
    rw [ann_wedge hx,cre_add,cre_scale,cre_wedge_l,cre_wedge_r hx]
    congr 1
    rw [← Complex.coe_smul]; push_cast; rfl
  have hneg (x y : State ι) : wedge (-x) y = -wedge x y := by
    funext s; simp [wedge]
  have hneg' (x y : State ι) : wedge x (-y) = -wedge x y := by
    funext s; simp [wedge]
  have main {p : ℕ} {x : State ι} (hx : Degree p x) :
      turnGen u d (wedge x y) = wedge (turnGen u d x) y + wedge x (turnGen u d y) := by
    simp only [turnGen,hdeg hx,sub_eq_add_neg,wedge_al,wedge_ar,hneg,hneg']; abel
  rw [sum_parts x,wedge_lsum,turnGen_sum,turnGen_sum,wedge_lsum,wedge_lsum,← sum_add_distrib]
  refine sum_congr rfl fun p _ => main (p := p) ?_
  intro s hs
  exact if_neg hs

theorem turn_wedge (hud : u ≠ d) (x y : State ι) :
    turn u d (wedge x y) = wedge (turn u d x) (turn u d y) := by
  have hneg (x y : State ι) : wedge (-x) y = -wedge x y := by
    funext s; simp [wedge]
  have hneg' (x y : State ι) : wedge x (-y) = -wedge x y := by
    funext s; simp [wedge]
  set J := turnGen u d with hJ
  have hw (x y : State ι) : J (wedge x y) = wedge (J x) y + wedge x (J y) := turnGen_wedge x y
  have ha (x y : State ι) : J (x+y) = J x + J y := turnGen_add x y
  have hc (x : State ι) : J (J (J x)) = -J x := turnGen_cube hud x
  have two {a : State ι} (h : a + a = 0) : a = 0 := by
    funext s
    have := congrFun h s
    simp only [Pi.add_apply,Pi.zero_apply] at this ⊢
    linear_combination this/2
  have three {a : State ι} (h : a + a + a = 0) : a = 0 := by
    funext s
    have := congrFun h s
    simp only [Pi.add_apply,Pi.zero_apply] at this ⊢
    linear_combination this/3
  have h3 : wedge (J (J x)) (J y) + wedge (J x) (J (J y)) = 0 := by
    have h := hc (wedge x y)
    simp only [hw,ha,hc,hneg,hneg'] at h
    apply three
    linear_combination h
  have h4 : wedge (J (J x)) (J (J y)) = wedge (J x) (J y) := by
    have h := congrArg J h3
    have hz : J (0 : State ι) = 0 := by funext s; simp [hJ,turnGen,cre,ann]
    simp only [hw,ha,hc,hneg,hneg',hz] at h
    have := two (a := wedge (J (J x)) (J (J y)) - wedge (J x) (J y)) (by linear_combination h)
    exact sub_eq_zero.mp this
  change wedge x y + J (wedge x y) + J (J (wedge x y)) =
    wedge (x + J x + J (J x)) (y + J y + J (J y))
  simp only [hw,ha,wedge_al,wedge_ar]
  linear_combination -h3 - h4

end
end B26.Fock
