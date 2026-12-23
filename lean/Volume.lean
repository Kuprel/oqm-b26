import UpDown
import Factor

/-!
The top coefficient of a triple product, written as the square of one real tensor. This is
the point where the shuffle signs of the two halves become phases of the three factors.
-/
namespace B26.Fock
open Finset B26.Reflect
open scoped ComplexConjugate
noncomputable section

/-- `x` vanishes on sets whose size has the other parity. -/
def Parity (p : ℕ) (x : State ι) := ∀ s, s.card % 2 ≠ p % 2 → x s = 0

lemma Degree.parity {ι : Type*} {p : ℕ} {x : State ι} (h : Degree p x) : Parity p x :=
  fun s hs => h s fun e => hs (by rw [e])

def quarter (n : ℕ) : ℂ := if n % 2 = 0 then 1 else Complex.I

/-- The phase absorbed in one factor. -/
def twist (r n : ℕ) : ℂ := quarter n * (-1:ℂ)^(n*r)

lemma norm_quarter (n : ℕ) : ‖quarter n‖ = 1 := by unfold quarter; split <;> simp

lemma norm_twist (r n : ℕ) : ‖twist r n‖ = 1 := by simp [twist,norm_quarter]

lemma twist_zero (n : ℕ) : twist 0 n = quarter n := by simp [twist]

/-- The common phase, which depends only on the number of sites. -/
def common (m : ℕ) : ℂ := if m % 2 = 0 then 1 else -Complex.I

lemma norm_common (m : ℕ) : ‖common m‖ = 1 := by unfold common; split <;> simp

lemma neg_one_mod (n : ℕ) : (-1:ℂ)^n = if n % 2 = 0 then 1 else -1 := by
  split
  next h => exact (Nat.even_iff.mpr h).neg_one_pow
  next h => exact (Nat.odd_iff.mpr (by omega)).neg_one_pow

/-- The shuffle sign is a common phase times one phase for each factor. -/
lemma shuffle_phase {b a' b' a'' b'' p q r : ℕ}
    (h' : (a'+b') % 2 = q % 2) (h'' : (a''+b'') % 2 = r % 2) (hr : (p+q+r) % 2 = 0) :
    (-1:ℂ)^((a'+a'')*b) * (-1:ℂ)^(a''*b') =
      common (b+b'+b'') * (twist p b * twist r b' * twist 0 b'') := by
  unfold twist
  rw [Nat.mul_zero,pow_zero,mul_one]
  simp only [neg_one_mod,common,quarter]
  rw [Nat.mul_mod (a'+a'') b,Nat.add_mod a' a'',Nat.mul_mod a'' b',Nat.mul_mod b p,
    Nat.mul_mod b' r,Nat.add_mod (b+b') b'',Nat.add_mod b b']
  have two (n : ℕ) : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases two b with hb|hb <;> rcases two b' with hb'|hb' <;> rcases two b'' with hb''|hb'' <;>
  rcases two p with hp|hp <;> rcases two r with hr'|hr' <;>
  · have ha' : a' % 2 = (b' % 2 + p % 2 + r % 2) % 2 := by omega
    have ha'' : a'' % 2 = (b'' % 2 + r % 2) % 2 := by omega
    norm_num [ha',ha'',hb,hb',hb'',hp,hr']

variable {κ ι : Type*} [LinearOrder κ] [LinearOrder ι] [Fintype κ] [Fintype ι]

/-- The coefficients of a form, arranged by its `up` and `down` parts. -/
def UpDown.mat (U : UpDown κ ι) (r : ℕ) (x : State ι) : Matrix (Finset κ) (Finset κ) ℂ :=
  fun A B => twist r B.card * x (U.join A B)

/-- The form with a given matrix. -/
def UpDown.form (U : UpDown κ ι) (X : Matrix (Finset κ) (Finset κ) ℂ) : State ι :=
  fun s => conj (quarter (U.parts.symm s).2.card) * X (U.parts.symm s).1 (U.parts.symm s).2

omit [Fintype ι] in
lemma UpDown.form_join (U : UpDown κ ι) (X : Matrix (Finset κ) (Finset κ) ℂ) (A B : Finset κ) :
    U.form X (U.join A B) = conj (quarter B.card) * X A B := by
  have : U.parts.symm (U.join A B) = (A,B) := U.parts.symm_apply_apply (A,B)
  rw [UpDown.form,this]

omit [Fintype ι] in
lemma UpDown.mat_form (U : UpDown κ ι) (X : Matrix (Finset κ) (Finset κ) ℂ) :
    U.mat 0 (U.form X) = X := by
  ext A B
  rw [UpDown.mat,U.form_join,← mul_assoc,twist_zero,Complex.mul_conj',norm_quarter]
  simp

lemma UpDown.hs_mat (U : UpDown κ ι) (r : ℕ) (x : State ι) : hs (U.mat r x) = sq x := by
  simp [hs,U.sq_join,UpDown.mat,norm_twist]

/-- The real tensor of the volume form on `κ`, with one weight for each factor. -/
def volume (a b c : ℝ) (p : Finset κ × Finset κ) : ℝ :=
  if Disjoint p.1 p.2 then
    (sign p.1 p.1ᶜ * sign p.2 (p.1 ∪ p.2)ᶜ).re * (a^p.1.card * b^p.2.card * c^(p.1 ∪ p.2)ᶜ.card)
  else 0

lemma volume_cast (a b c : ℝ) {p : Finset κ × Finset κ} (h : Disjoint p.1 p.2) :
    ((volume a b c p : ℝ) : ℂ) = sign p.1 p.1ᶜ * sign p.2 (p.1 ∪ p.2)ᶜ *
      ((a:ℂ)^p.1.card * (b:ℂ)^p.2.card * (c:ℂ)^(p.1 ∪ p.2)ᶜ.card) := by
  have : (((sign p.1 p.1ᶜ * sign p.2 (p.1 ∪ p.2)ᶜ).re : ℝ) : ℂ) =
      sign p.1 p.1ᶜ * sign p.2 (p.1 ∪ p.2)ᶜ :=
    Complex.conj_eq_iff_re.mp (by simp [sign,phase])
  rw [volume,if_pos h,Complex.ofReal_mul,this]
  push_cast; rfl

lemma volume_sq (a b c : ℝ) {p : Finset κ × Finset κ} (h : Disjoint p.1 p.2) :
    volume a b c p * volume a b c p =
      (a^2)^p.1.card * (b^2)^p.2.card * (c^2)^(p.1 ∪ p.2)ᶜ.card := by
  have hs (s t : Finset κ) : sign s t * sign s t = 1 := by
    simp [sign,← prod_mul_distrib,phase_sq]
  have : ((volume a b c p * volume a b c p : ℝ) : ℂ) =
      (((a^2)^p.1.card * (b^2)^p.2.card * (c^2)^(p.1 ∪ p.2)ᶜ.card : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul,volume_cast a b c h]
    push_cast
    linear_combination (((a:ℂ)^p.1.card * (b:ℂ)^p.2.card * (c:ℂ)^(p.1 ∪ p.2)ᶜ.card)^2 *
      (sign p.2 (p.1 ∪ p.2)ᶜ * sign p.2 (p.1 ∪ p.2)ᶜ)) * hs p.1 p.1ᶜ +
      ((a:ℂ)^p.1.card * (b:ℂ)^p.2.card * (c:ℂ)^(p.1 ∪ p.2)ᶜ.card)^2 * hs p.2 (p.1 ∪ p.2)ᶜ
  exact_mod_cast this

/-- The top coefficient of a triple product. -/
def top (x y z : State ι) : ℂ := wedge x (wedge y z) univ

lemma top_sum (x y z : State ι) : top x y z =
    ∑ s, ∑ t, if Disjoint s t then
      sign s sᶜ * sign t (s ∪ t)ᶜ * (x s * y t * z (s ∪ t)ᶜ) else 0 := by
  rw [top,wedge,powerset_univ]
  refine sum_congr rfl fun s _ => ?_
  rw [wedge,mul_sum,← sum_filter]
  have h : (univ \ s).powerset = univ.filter (Disjoint s) := by
    ext t
    simp [subset_sdiff,disjoint_comm]
  rw [h]
  refine sum_congr rfl fun t _ => ?_
  have e : (univ \ s) \ t = (s ∪ t)ᶜ := by ext; simp
  rw [e,← compl_eq_univ_sdiff]
  ring

/-- The weighted triple product. -/
def pairing (a b c : ℝ) (x y z : State ι) : ℂ :=
  top (grade (fun n => (a:ℂ)^n) x) (grade (fun n => (b:ℂ)^n) y) (grade (fun n => (c:ℂ)^n) z)

def UpDown.kern (a b c : ℝ) (X Y Z : Matrix (Finset κ) (Finset κ) ℂ) : ℂ :=
  kernel (volume a b c) Prod.fst Prod.snd (fun p => (p.1 ∪ p.2)ᶜ) X Y Z

theorem UpDown.pairing_eq (U : UpDown κ ι) (a b c : ℝ) {p q r : ℕ} (hr : (p+q+r) % 2 = 0)
    {x y z : State ι} (hx : Parity p x) (hy : Parity q y) (hz : Parity r z) :
    pairing a b c x y z = common (Fintype.card κ) *
      kern a b c (U.mat p x) (U.mat r y) (U.mat 0 z) := by
  rw [pairing,top_sum,U.sum_join]
  simp_rw [U.sum_join]
  rw [kern,kernel,Fintype.sum_prod_type,mul_sum]
  refine sum_congr rfl fun A _ => ?_
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun A' _ => ?_
  rw [Fintype.sum_prod_type,mul_sum]
  refine sum_congr rfl fun B _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun B' _ => ?_
  simp only [U.join_disjoint]
  by_cases hA : Disjoint A A'
  swap
  · simp [hA,volume]
  by_cases hB : Disjoint B B'
  swap
  · simp [hB,volume]
  rw [if_pos ⟨hA,hB⟩,volume_cast a b c (p := (A,A')) hA,volume_cast a b c (p := (B,B')) hB]
  have hc (S T : Finset κ) : (U.join S T)ᶜ = U.join Sᶜ Tᶜ := by
    rw [U.ext_iff']; simp
  simp only [U.join_union,hc,U.sign_join,UpDown.mat,grade,U.card_join]
  by_cases h1 : (A.card+B.card) % 2 = p % 2
  swap
  · rw [hx _ (by rwa [U.card_join])]; simp
  by_cases h2 : (A'.card+B'.card) % 2 = q % 2
  swap
  · rw [hy _ (by rwa [U.card_join])]; simp
  by_cases h3 : ((A∪A')ᶜ.card+(B∪B')ᶜ.card) % 2 = r % 2
  swap
  · rw [hz _ (by rwa [U.card_join])]; simp
  have cA : Aᶜ.card = A'.card + (A∪A')ᶜ.card := by
    have := card_union_of_disjoint hA
    have := card_compl A; have := card_compl (A∪A'); have := card_le_univ (A∪A')
    omega
  have cB : B.card + B'.card + (B∪B')ᶜ.card = Fintype.card κ := by
    have := card_union_of_disjoint hB
    have := card_compl (B∪B'); have := card_le_univ (B∪B')
    omega
  have key := shuffle_phase (b := B.card) h2 h3 hr
  rw [cB,← cA] at key
  simp only [pow_add]
  linear_combination (sign A Aᶜ * sign B Bᶜ * sign A' (A∪A')ᶜ * sign B' (B∪B')ᶜ *
    ((a:ℂ)^A.card * (a:ℂ)^B.card * x (U.join A B)) *
    ((b:ℂ)^A'.card * (b:ℂ)^B'.card * y (U.join A' B')) *
    ((c:ℂ)^(A∪A')ᶜ.card * (c:ℂ)^(B∪B')ᶜ.card * z (U.join (A∪A')ᶜ (B∪B')ᶜ))) * key

end
end B26.Fock
