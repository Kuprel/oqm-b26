import B26.TwoVacant

/-! The mixed terms in the sum of squares after adjoining an orbital. -/
namespace B26.Color.Removal
open Finset B26.Fock
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι]
variable {p q r : ℕ} {x y z : State ι}

lemma split_norm (i : ι) (x : State ι) :
    Fock.sq x = Fock.sq (shrink ({i}:Finset ι)ᶜ x) +
      Fock.sq (shrink ({i}:Finset ι)ᶜ (ann i x)) := by
  have a : Deficit.skips i (ann i (cre i x)) := by
    intro t h; rw [emptyOcc,if_pos h]
  have b : Deficit.skips i (ann i x) := by
    intro t h; simp [ann,h]
  have c : shrink ({i}:Finset ι)ᶜ x = shrink ({i}:Finset ι)ᶜ (ann i (cre i x)) := by
    funext s
    have ho : i ∉ s.map (embedSites ({i}:Finset ι)ᶜ) := by
      intro h
      obtain ⟨j,_,hj⟩ := mem_map.mp h
      have hj' := j.property
      change (j:ι) = i at hj
      simp [hj] at hj'
    simp [shrink,emptyOcc,ho]
  have u : ann i (cre i x) + cre i (ann i x) = x := by
    funext s;by_cases h : i ∈ s <;> simp [emptyOcc,Fock.occ,h]
  have v : ip (ann i (cre i x)) x = Fock.sq (ann i (cre i x)) := by
    unfold ip Fock.sq
    unfold ip
    refine sum_congr rfl fun t _ => ?_
    by_cases h : i ∈ t <;> simp [emptyOcc,h]
  rw [c,a.size,b.size,← v]
  change ip x x = _ + ip (ann i x) (ann i x)
  rw [← adjoint,← ip_add,u]

def mix (k : ℕ) (x y u v : State ι) : State ι :=
  wedge u y + ((-1:ℂ)^k) • wedge x v

def added (p q r : ℕ) (x y z u v w : State ι) : ℝ :=
  Fock.sq (mix p x y u v) + Fock.sq (mix q y z v w) + Fock.sq (mix r z x w u)

lemma split_product (dx : Degree p x) (i : ι) (y : State ι) :
    let f := shrink ({i}:Finset ι)ᶜ
    Fock.sq (wedge x y) = Fock.sq (wedge (f x) (f y)) +
      Fock.sq (mix p (f x) (f y) (f (ann i x)) (f (ann i y))) := by
  dsimp only
  rw [split_norm i,ann_wedge dx,mix,← shrink_product,← shrink_product,← shrink_product]
  rfl

/-- A scale-invariant condition on the single-occupancy contribution.
It is quadratic only on the side where the mixed term is large. -/
def Line (B S R P A : ℝ) : Prop :=
  2*A ≤ B*S*P ∨ A^2 + B*R*P^2 ≤ B*S*P*A

lemma Line.bound {B S R P A : ℝ} (h : Line B S R P A)
    (hb : 0 < B) (h0 : 4*R ≤ B*S^2) : 4*(R+A) ≤ B*(S+P)^2 := by
  rcases h with h|h
  · nlinarith only [h,h0,mul_nonneg hb.le (sq_nonneg P)]
  by_cases hp : P = 0
  · rw [hp] at h ⊢
    nlinarith only [h,h0,sq_nonneg A]
  apply le_of_mul_le_mul_left _ (mul_pos hb (sq_pos_of_ne_zero hp))
  linear_combination 4*h + sq_nonneg (2*A-B*S*P-B*P^2)


def Step (ι : Type) [LinearOrder ι] [Fintype ι] (p q r : ℕ) (B : ℝ) : Prop :=
  ∀ x y z u v w : State ι, Degree p x → Degree q y → Degree r z →
    Degree (p-1) u → Degree (q-1) v → Degree (r-1) w →
    Line B (mass3 x y z) (pairSum x y z) (mass3 u v w) (added p q r x y z u v w)

theorem next_sum {B : ℝ} (hb : 0 < B) (i : ι)
    (h0 : ∀ x y z : State ↥(({i}:Finset ι)ᶜ),
        Degree (p+1) x → Degree (q+1) y → Degree (r+1) z →
        4*pairSum x y z ≤ B*(mass3 x y z)^2)
    (h1 : Step ↥(({i}:Finset ι)ᶜ) (p+1) (q+1) (r+1) B) :
    SumBound ι (p+1) (q+1) (r+1) B := by
  intro x y z dx dy dz h
  let s : Finset ι := ({i}:Finset ι)ᶜ
  have d1 := shrink_deg dx s
  have d2 := shrink_deg dy s
  have d3 := shrink_deg dz s
  have g := (h1 _ _ _ _ _ _ d1 d2 d3 (shrink_deg (ann_deg dx i) s)
    (shrink_deg (ann_deg dy i) s) (shrink_deg (ann_deg dz i) s)).bound hb (h0 _ _ _ d1 d2 d3)
  have e : mass3 (shrink s x) (shrink s y) (shrink s z) +
      mass3 (shrink s (ann i x)) (shrink s (ann i y)) (shrink s (ann i z)) = 2 := by
    unfold mass3 at h ⊢
    rw [split_norm i x,split_norm i y,split_norm i z] at h
    unfold s
    linarith only [h]
  rw [e] at g
  unfold pairSum added at g
  rw [pairSum,split_product dx i,split_product dy i,split_product dz i]
  dsimp only [s] at g ⊢
  linarith only [g]


theorem previous (h : Controls ι 1) (hd : Fintype.card ι + 2 = p+q+r)
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (dx : Degree p x) (dy : Degree q y) (dz : Degree r z) :
    4*pairSum x y z ≤ factor p q r * (mass3 x y z)^2 := by
  have a := h q r (p-2) (by omega)
  have b := h r p (q-2) (by omega)
  have c := h p q (r-2) (by omega)
  simp only [Scaled,one_mul,factor] at a b c
  rw [show (p-2)/2=p/2-1 by omega,← yang_cycle (p/2-1)] at a
  rw [show (q-2)/2=q/2-1 by omega,← yang_cycle (q/2-1)] at b
  rw [show (r-2)/2=r/2-1 by omega,← yang_cycle (r/2-1)] at c
  exact two_vacant (by omega) (by omega) (by omega) a b c dx dy dz

theorem controls {m : ℕ} (he : Fintype.card ι = 2*m)
    (U : ∀ n K : ℕ, n ≤ m → K ≤ 2*n → DensityBound ι (2*n) K (catalogue m n K)) :
    Controls ι 1 := by
  apply controls_of_hard he le_rfl
  intro p q r hd hard
  unfold Hard at hard
  let n := (p+q)/2
  have n1 : 2*n = p+q := by unfold n; omega
  have a : n ≤ m := by omega
  have b : p ≤ 2*n := by omega
  have t := (triple_iff he a b).mp (U n p a b)
  rw [show 2*n-p=q by omega,show Fintype.card ι - 2*n = r by omega] at t
  rw [Scaled,one_mul]
  exact t

/-- All dimensions follow from the mixed term estimate on the
smaller space. One may assume all Yang bounds there. -/
theorem all_of_step
    (H : ∀ (κ : Type) [LinearOrder κ] [Fintype κ] (a b c : ℕ),
      2 ≤ a → a ≤ b → 2 ≤ c → Fintype.card κ = 2*(a+b+c) → Controls κ 1 →
      Step κ (2*b+1) (2*a+1) (2*c) (yang b a c))
    {m n K : ℕ} (he : Fintype.card ι = 2*m) (hn : n ≤ m) (hk : K ≤ 2*n) :
    DensityBound ι (2*n) K (catalogue m n K) := by
  induction m generalizing ι n K with
  | zero =>
    apply all_of_sum he hn hk
    intros;omega
  | succ m ih =>
    apply all_of_sum he hn hk
    intro a b c ha hab hc hd
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card ι by omega)
    refine ⟨i,?_⟩
    let s : Finset ι := ({i}:Finset ι)ᶜ
    have h1 : Fintype.card s = 2*m+1 := by
      unfold s; rw [Fintype.card_coe,card_compl,card_singleton];omega
    obtain ⟨j⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card s by omega)
    let t : Finset s := ({j}:Finset s)ᶜ
    have h2 : Fintype.card t = 2*m := by
      unfold t; rw [Fintype.card_coe,card_compl,card_singleton];omega
    have h3 : Controls t 1 := controls h2 (fun _ _ h k => ih h2 h k)
    have h4 := H t a b c ha hab hc (by omega) h3
    have e : yang b a c = factor (2*b+1) (2*a+1) (2*c) := by
      rw [factor,show (2*b+1)/2=b by omega,show (2*a+1)/2=a by omega,show 2*c/2=c by omega]
    rw [e] at h4
    obtain ⟨d,hc'⟩ := Nat.exists_eq_succ_of_ne_zero (show 2*c ≠ 0 by omega)
    change 2*c = d+1 at hc'
    rw [hc'] at h4 ⊢
    apply next_sum (factor_pos ..) j _ h4
    intro x y z dx dy dz
    exact previous (ι:=↥t) (p:=2*b+1) (q:=2*a+1) (r:=d+1) h3 (by omega) (by omega) (by omega) (by omega) dx dy dz

end
end B26.Color.Removal
