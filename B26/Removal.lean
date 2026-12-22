import B26.NoThree
import B26.EightEstimate

/-!
Deleting one orbital of an extremizing triple preserves the value
as a sum of three squared product norms. The remaining inputs now
have total squared norm two, allowing zero inputs without division.
-/
namespace B26.Color.Removal
open Finset B26.Fock
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι]
variable {p q r m n K : ℕ} {x y u : State ι} {D : ℝ}

def mass3 (x y z : State ι) := Fock.sq x + Fock.sq y + Fock.sq z

def pairSum (x y z : State ι) :=
  Fock.sq (wedge x y) + Fock.sq (wedge y z) + Fock.sq (wedge z x)

structure Extremal (p q r : ℕ) (x y : State ι) : Prop extends Maximizes p q x y where
  dim : Fintype.card ι = p+q+r
  positive : 0 < Fock.sq (wedge x y)

theorem Extremal.rotate (h : Extremal p q r x y) : Maximizes q r y (third x y) :=
  h.toMaximizes.rotate h.dim h.positive

theorem Extremal.count (h : Extremal p (q+1) (r+1) x y) (hu : Degree 1 u) :
    Fock.sq (rightCut u x) + Fock.sq (rightCut u y) +
      Fock.sq (rightCut u (third x y)) = Fock.sq u := by
  have e := h.rotate.single hu
  rw [h.toMaximizes.third_sq h.dim, h.toMaximizes.third_product h.dim,
    rightCut_scale, sq_scale, Real.sq_sqrt h.positive.le, cut_holes h.dx, holes_sq,
    swap_energy h.dx hu, single_order hu,h.nx,mul_one] at e
  have a := mul_left_cancel₀ h.positive.ne' e
  linarith only [a]

theorem Extremal.third_left_sq (h : Extremal p q r x y) :
    Fock.sq (wedge (third x y) x) = Fock.sq (wedge x y) := by
  have ht : Fintype.card ι = r+p+q := by have := h.dim; omega
  have hb := h.bound.cycle ht h.positive.le
  refine le_antisymm (by simpa only [h.rotate.ny,h.nx,mul_one] using (hb _ _ h.rotate.dy h.dx)) ?_
  have e := ip_sq (holes (wedge (third x y) x)) y
  rw [holes_sq,h.ny,mul_one,← volume_left,wedge_assoc h.rotate.dy,
    wedge_swap h.rotate.dy (wedge_deg h.dx h.dy), Pi.smul_apply,
    Complex.real_smul,Complex.re_ofReal_mul,volume_left,third,ip_comm,ip_smul,
    ← show Fock.sq (holes (wedge x y)) = ip (holes (wedge x y)) (holes (wedge x y)) from rfl,
    holes_sq,mul_pow,pow_right_comm,neg_sq,one_pow,one_pow,one_mul,mul_pow,inv_pow,
    Real.sq_sqrt h.positive.le] at e
  rw [pow_two,← mul_assoc,inv_mul_cancel₀ h.positive.ne',one_mul] at e
  exact e

theorem Extremal.left_pair (h : Extremal p q r x y) :
    Maximizes r p (third x y) x where
  dx := h.rotate.dy
  dy := h.dx
  nx := h.rotate.ny
  ny := h.nx
  bound := by
    rw [h.third_left_sq]
    have := h.dim
    exact h.bound.cycle (by omega) h.positive.le

lemma orbital_norm (hu : Degree 1 u) :
    ∑ i, ‖ann i u ∅‖^2 = Fock.sq u := by
  have e := ann_trace hu
  rw [Nat.cast_one,one_mul] at e
  rw [← e]
  refine sum_congr rfl fun i _ => ?_
  rw [sq_eq,sum_eq_single_of_mem ∅ (mem_univ _)]
  intro s _ hs
  rw [ann_deg hu i s (mt card_eq_zero.mp hs)];simp

lemma vacant_loss (h : Maximizes (p+1) (q+1) x y)
    {e : ι → ℂ} (he : ∑ i, ‖e i‖^2 = 1) :
    Fock.sq (wedge (vacant e x) (vacant e y)) =
      Fock.sq (wedge x y) * (1 - Fock.sq (annihilate e x) - Fock.sq (annihilate e y)) := by
  rw [vacant_wedge h.dx, vacant, empty_component e he, best_trace h.dx h.dy h.nx h.ny h.bound]
  ring

theorem Extremal.delete (h : Extremal (p+1) (q+1) (r+1) x y)
    (hu : Degree 1 u) (nu : Fock.sq u = 1) :
    let e := fun i => ann i u ∅
    mass3 (vacant e x) (vacant e y) (vacant e (third x y)) = 2 ∧
    pairSum (vacant e x) (vacant e y) (vacant e (third x y)) = Fock.sq (wedge x y) := by
  dsimp only
  have he := (orbital_norm hu).trans nu
  have hoc := h.count hu
  simp only [cut_single hu,nu] at hoc
  constructor
  · simp only [mass3,vacant,empty_component _ he,h.nx,h.ny,h.rotate.ny]
    linarith only [hoc]
  · rw [pairSum,vacant_loss h.toMaximizes he,vacant_loss h.rotate he,
      vacant_loss h.left_pair he,h.toMaximizes.third_sq h.dim,h.third_left_sq]
    linear_combination -2 * Fock.sq (wedge x y) * hoc

end
end B26.Color.Removal

namespace B26.Color.Removal
open Finset B26.Fock
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι]
variable {p q r m n K : ℕ} {x y u : State ι} {D : ℝ}

/-- In one fewer orbital the three degrees exceed the dimension by one. -/
def SumBound (ι : Type) [LinearOrder ι] [Fintype ι] (p q r : ℕ) (B : ℝ) : Prop :=
  ∀ x y z : State ι, Degree p x → Degree q y → Degree r z →
    mass3 x y z = 2 → pairSum x y z ≤ B

theorem Extremal.deficit (h : Extremal (p+1) (q+1) (r+1) x y) (i : ι) :
    ∃ a b c : State ↥(({i}:Finset ι)ᶜ), Degree (p+1) a ∧ Degree (q+1) b ∧ Degree (r+1) c ∧
    mass3 a b c = 2 ∧ pairSum a b c = Fock.sq (wedge x y) := by
  obtain ⟨u,hu,nu,_⟩ := pick_peak y i
  let e (j : ι) := ann j u ∅
  have he : ∑ j, ‖e j‖^2 = 1 := (orbital_norm hu).trans nu
  obtain ⟨v,hv⟩ := clear_orbital e he i
  let f (w : State ι) := shrink ({i}:Finset ι)ᶜ (mirror v (vacant e w))
  have a (w : State ι) : Fock.sq (f w) = Fock.sq (vacant e w) := by
    unfold f
    rw [absent_sq (hv _ (ann_vacant he w)),mirror_sq]
  have b {k : ℕ} {w : State ι} (hw : Degree (k+1) w) (t : State ι) :
      Fock.sq (wedge (f w) (f t)) = Fock.sq (wedge (vacant e w) (vacant e t)) := by
    unfold f
    rw [← shrink_product,mirror_wedge (vacant_deg hw e),vacant_wedge hw,
      absent_sq (hv _ (ann_vacant he _)),mirror_sq]
  have c {k : ℕ} {w : State ι} (hw : Degree (k+1) w) :
      Degree (k+1) (f w) := shrink_deg (mirror_deg (vacant_deg hw e) v) _
  refine ⟨_,_,_,c h.dx,c h.dy,c h.rotate.dy,?_,?_⟩
  · simp only [mass3,a]
    exact (h.delete hu nu).1
  · rw [pairSum,b h.dx,b h.dy,b h.rotate.dy]
    exact (h.delete hu nu).2

theorem bound_of_sum (hd : Fintype.card ι = p+1+(q+1)+(r+1)) {B : ℝ}
    (hb : 0 ≤ B) (i : ι) (H : SumBound ↥(({i}:Finset ι)ᶜ) (p+1) (q+1) (r+1) B) :
    Bound ι (p+1) (q+1) B := by
  apply reduce_max hb
  intro x y dx dy nx ny pos h
  have a : Extremal (p+1) (q+1) (r+1) x y := ⟨⟨dx,dy,nx,ny,h⟩,hd,pos⟩
  obtain ⟨u,v,w,du,dv,dw,me,ee⟩ := a.deficit i
  rw [← ee]
  exact H u v w du dv dw me

theorem all_of_sum (he : Fintype.card ι = 2*m) (hn : n ≤ m) (hk : K ≤ 2*n)
    (H : ∀ a b c : ℕ, 2 ≤ a → a ≤ b → 2 ≤ c → Fintype.card ι = 2*b+1+(2*a+1)+2*c →
      ∃ i : ι, SumBound ↥(({i}:Finset ι)ᶜ) (2*b+1) (2*a+1) (2*c)
        (factor (2*b+1) (2*a+1) (2*c))) :
    DensityBound ι (2*n) K (catalogue m n K) := by
  apply all_of_five he hn hk
  intro a b c ha hab hc x y D h
  obtain ⟨i,hi⟩ := H a b c ha hab hc h.dim
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show 2*c ≠ 0 by omega)
  change 2*c = k+1 at hk
  rw [hk] at h hi
  have hm := bound_of_sum h.dim (factor_pos ..).le i hi x y h.dx h.dy
  rw [h.nx,h.ny,mul_one,mul_one,h.sharp] at hm
  exact not_lt.mpr hm (lt_mul_of_one_lt_left (factor_pos ..) h.large)

end
end B26.Color.Removal

/-! Extending an input with a vacant coordinate, and the orthogonal
decomposition by that coordinate. -/
namespace B26.Color.Removal.Deficit
open Finset B26.Fock
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι]
variable {p q r : ℕ} {x y z : State ι} {i : ι}

def skips (i : ι) (x : State ι) := ∀ t, i ∈ t → x t = 0
def uses (i : ι) (x : State ι) := ∀ t, i ∉ t → x t = 0

omit [Fintype ι] in
lemma skips.product (a : skips i x) (b : skips i y) : skips i (wedge x y) := by
  intro t ht
  rw [wedge]
  refine sum_eq_zero fun u _ => ?_
  by_cases h : i ∈ u
  · rw [a _ h,mul_zero,zero_mul]
  rw [b _ (mem_sdiff.mpr ⟨ht,h⟩),mul_zero]

lemma skips.dual (a : skips i x) : uses i (holes x) := by
  intro t ht
  simp [holes,a _ (mem_compl.mpr ht)]

omit [LinearOrder ι] [Fintype ι] in
lemma uses.scale (a : uses i x) (s : ℝ) : uses i (s • x) := by
  intro t ht; simp [a _ ht]

omit [Fintype ι] in
lemma uses.left (a : uses i x) (y : State ι) : uses i (wedge x y) := by
  intro t ht
  rw [wedge]
  refine sum_eq_zero fun u hu => ?_
  rw [a _ (notMem_mono (mem_powerset.mp hu) ht),mul_zero,zero_mul]

omit [Fintype ι] in
lemma uses.right (a : uses i y) (x : State ι) : uses i (wedge x y) := by
  intro t ht
  rw [wedge]
  refine sum_eq_zero fun u _ => ?_
  rw [a _ (notMem_mono sdiff_subset ht),mul_zero]

omit [Fintype ι] in
lemma uses.vanish (a : uses i x) (b : uses i y) : wedge x y = 0 := by
  funext t
  rw [wedge]
  refine sum_eq_zero fun u _ => ?_
  by_cases h : i ∈ u
  · rw [b _ (by simp [h]),mul_zero]
  rw [a _ h,mul_zero,zero_mul]

lemma orth (a : uses i x) (b : skips i y) : ip x y = 0 := by
  unfold ip
  refine sum_eq_zero fun t _ => ?_
  by_cases h : i ∈ t
  · simp [b _ h]
  simp [a _ h]

lemma norm_add (a : uses i x) (b : skips i y) (s : ℝ) :
    Fock.sq (s • x + y) = Fock.sq x * s^2 + Fock.sq y := by
  rw [sq_expand,orth a b];ring

lemma skips.size (a : skips i x) : Fock.sq (shrink ({i}:Finset ι)ᶜ x) = Fock.sq x := by
  apply shrink_full
  intro t ht
  obtain ⟨j,hj,hj'⟩ := not_subset.mp ht
  simp at hj'; subst j
  exact a _ hj

lemma lift_form (i : ι) (b : State ↥(({i}:Finset ι)ᶜ)) (hb : Degree p b) :
    ∃ x : State ι, Degree p x ∧ skips i x ∧ shrink ({i}:Finset ι)ᶜ x = b := by
  classical
  let s : Finset ι := ({i}:Finset ι)ᶜ
  let x : State ι := fun t => if h : ∃ a : Finset s, a.map (embedSites s) = t
    then b h.choose else 0
  refine ⟨x,?_,?_,?_⟩
  · intro t ht
    unfold x
    split
    · rename_i h
      exact hb h.choose (by rw [← card_map (embedSites s),h.choose_spec]; exact ht)
    rfl
  · intro t ht
    unfold x
    split
    · rename_i h
      have l := embed_subset s h.choose
      rw [h.choose_spec] at l
      have a := l ht
      simp [s] at a
    rfl
  · funext a
    have h : ∃ b : Finset s, b.map (embedSites s) = a.map (embedSites s) := ⟨a,rfl⟩
    change x (a.map (embedSites s)) = b a
    rw [show x (a.map (embedSites s)) = b h.choose from dif_pos h]
    exact congrArg b ((map_injective (embedSites s)) h.choose_spec)

end
end B26.Color.Removal.Deficit

namespace B26.Color.Removal.Deficit
open Finset B26.Fock
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι]
variable {p q r : ℕ} {x y z u v w : State ι} {i : ι}

def vol (x y z : State ι) : ℝ := (wedge (wedge x y) z univ).re

lemma spread (a : skips i x) (b : skips i y) (c : skips i z)
    (d : uses i u) (e : uses i v) (f : uses i w) :
    vol (u+x) (v+y) (w+z) = vol u y z + vol x v z + vol x y w := by
  simp only [vol,wedge_al,wedge_ar,d.vanish e,(d.left y).vanish f,
    (e.right x).vanish f,((a.product b).product c) univ (mem_univ i),Pi.add_apply,
    Complex.add_re,zero_add,add_zero]
  ring

omit [LinearOrder ι] [Fintype ι] in
lemma deg_sum (dx : Degree p x) (du : Degree p u) (a : ℝ) : Degree p (a • u + x) := by
  intro t ht
  simp [dx t ht,du t ht]

lemma first (dx : Degree p (holes (wedge y z))) (dy : Degree q y) (dz : Degree r z)
    (a : ℝ) :
    vol ((a * (-1:ℝ)^(p*(q+r))) • holes (wedge y z)) y z = a * Fock.sq (wedge y z) := by
  rw [vol,wedge_singleL,wedge_singleL,wedge_assoc dx,wedge_swap dx (wedge_deg dy dz),
    smul_smul,mul_assoc,← pow_two,pow_right_comm,neg_sq,one_pow,one_pow,mul_one,
    Pi.smul_apply,Complex.real_smul,Complex.re_ofReal_mul,volume_right]
  rfl

lemma second (dx : Degree p x) (dy : Degree q (holes (wedge x z))) (dz : Degree r z)
    (a : ℝ) :
    vol x ((a * (-1:ℝ)^(q*r)) • holes (wedge x z)) z = a * Fock.sq (wedge x z) := by
  rw [vol,wedge_singleR,wedge_singleL,wedge_assoc dx,wedge_swap dy dz,
    wedge_singleR,← wedge_assoc dx,smul_smul,mul_assoc,← pow_two,pow_right_comm,neg_sq,
    one_pow,one_pow,mul_one,Pi.smul_apply,Complex.real_smul,Complex.re_ofReal_mul,volume_right]
  rfl

lemma last (x y : State ι) (a : ℝ) :
    vol x y (a • holes (wedge x y)) = a * Fock.sq (wedge x y) := by
  rw [vol,wedge_singleR,Pi.smul_apply,Complex.real_smul,Complex.re_ofReal_mul,volume_right]
  rfl

lemma restore (hd : Fintype.card ι = p+q+r)
    (dx : Degree p x) (dy : Degree q y) (dz : Degree r z)
    (ax : skips i x) (ay : skips i y) (az : skips i z) (t : ℝ) :
    ∃ a b c : State ι, Degree p a ∧ Degree q b ∧ Degree r c ∧
      mass3 a b c = mass3 x y z + t^2 * pairSum x y z ∧
      vol a b c = t * pairSum x y z := by
  have d1 := holes_degree (q:=p) (by omega : Fintype.card ι = q+r+p) (wedge_deg dy dz)
  have d2 := holes_degree (q:=q) (by omega : Fintype.card ι = p+r+q) (wedge_deg dx dz)
  have d3 := holes_degree hd (wedge_deg dx dy)
  refine ⟨_,_,_,deg_sum dx d1 (t * (-1:ℝ)^(p*(q+r))),
    deg_sum dy d2 (t * (-1:ℝ)^(q*r)), deg_sum dz d3 t,?_,?_⟩
  · rw [mass3,norm_add (ay.product az).dual ax,norm_add (ax.product az).dual ay,
      norm_add (ax.product ay).dual az,holes_sq,holes_sq,holes_sq,mul_pow,mul_pow,
      pow_right_comm (-1:ℝ) _ 2,pow_right_comm (-1:ℝ) _ 2,neg_sq,one_pow,one_pow,
      mass3,pairSum,swap_energy dx dz]
    ring
  · rw [spread ax ay az ((ay.product az).dual.scale _) ((ax.product az).dual.scale _)
        ((ax.product ay).dual.scale _),first d1 dy dz,second dx d2 dz,last,pairSum,swap_energy dx dz]
    ring

end
end B26.Color.Removal.Deficit

namespace B26.Color.Removal.Deficit
open Finset B26.Fock
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι]
variable {p q r : ℕ} {x y z : State ι} {i : ι} {B : ℝ}

lemma triple_unit {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs : x+y+z=3) : x*y*z ≤ 1 := by
  have eq : x+y=3-z := by linarith
  have a := mul_nonneg (sq_nonneg (x-y)) hz
  have b := mul_nonneg (sq_nonneg (z-1)) (show 0 ≤ 4-z by linarith)
  linarith only [a,b,congrArg (fun t : ℝ => t^2*z) eq]

lemma vol_bound (h : Bound ι p q B) (hb : 0 ≤ B) (dx : Degree p x) (dy : Degree q y)
    (hm : mass3 x y z = 3) : vol x y z ^ 2 ≤ B := by
  rw [vol,volume_left]
  refine (ip_sq _ _).trans ?_
  rw [holes_sq]
  refine (mul_le_mul_of_nonneg_right (h x y dx dy) (sq_nn z)).trans ?_
  rw [mul_assoc B,mul_assoc B]
  exact mul_le_of_le_one_right hb (triple_unit (sq_nn _) (sq_nn _) (sq_nn _) hm)

theorem sum_skips (hd : Fintype.card ι = p+q+r)
    (h : Bound ι p q B) (hb : 0 ≤ B) (dx : Degree p x) (dy : Degree q y)
    (dz : Degree r z) (ax : skips i x) (ay : skips i y) (az : skips i z)
    (hm : mass3 x y z = 2) : pairSum x y z ≤ B := by
  rcases le_or_gt (pairSum x y z) 0 with ht|ht
  · exact ht.trans hb
  obtain ⟨a,b,c,da,db,dc,me,ve⟩ := restore hd dx dy dz ax ay az (Real.sqrt (pairSum x y z))⁻¹
  rw [hm,inv_pow,Real.sq_sqrt ht.le,inv_mul_cancel₀ ht.ne'] at me
  norm_num at me
  have g := vol_bound h hb da db me
  rw [ve,mul_pow,inv_pow,Real.sq_sqrt ht.le,pow_two,← mul_assoc,inv_mul_cancel₀ ht.ne',
    one_mul] at g
  exact g

theorem sum_of_bound (hd : Fintype.card ι = p+q+r)
    (h : Bound ι p q B) (hb : 0 ≤ B) (i : ι) :
    SumBound ↥(({i}:Finset ι)ᶜ) p q r B := by
  intro a b c da db dc hm
  obtain ⟨x,dx,ax,rfl⟩ := lift_form i a da
  obtain ⟨y,dy,ay,rfl⟩ := lift_form i b db
  obtain ⟨z,dz,az,rfl⟩ := lift_form i c dc
  rw [mass3,ax.size,ay.size,az.size] at hm
  rw [pairSum,← shrink_product,← shrink_product,← shrink_product,
    (ax.product ay).size,(ay.product az).size,(az.product ax).size]
  exact sum_skips hd h hb dx dy dz ax ay az hm

end
end B26.Color.Removal.Deficit

namespace B26.Color.Removal
open Finset B26.Fock
noncomputable section

/-- The sum inequality one orbital lower has exactly the same sharp
constant as the unrestricted product inequality. -/
theorem bound_iff_sum {ι : Type} [LinearOrder ι] [Fintype ι]
    {p q r : ℕ} (hd : Fintype.card ι = p+1+(q+1)+(r+1))
    {B : ℝ} (hb : 0 ≤ B) (i : ι) :
    Bound ι (p+1) (q+1) B ↔ SumBound ↥(({i}:Finset ι)ᶜ) (p+1) (q+1) (r+1) B :=
  ⟨fun h => Deficit.sum_of_bound hd h hb i, bound_of_sum hd hb i⟩

end
end B26.Color.Removal
