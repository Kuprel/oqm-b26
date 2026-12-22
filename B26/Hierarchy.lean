import B26.SelfTransfer
import B26.Convolution

/-!
A sufficient inequality using even marginals of either odd input.
The proof only uses their Rayleigh bounds. At a largest ratio the
constant term improves strictly, so either orientation is enough.
-/
namespace B26.Color
open Finset B26.Fock
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι]
variable {a b c m n K : ℕ} {x y : State ι} {D : ℝ}

/-- The weights are fixed by the other two degrees. Only the positive
even cuts of x occur on the right. -/
def FromCuts (a b c : ℕ) (x y : State ι) : Prop :=
  ∀ L : ℕ → ℝ, (∀ k, 1 ≤ k → k ≤ a → ∀ v : State ι, Degree (2*k) v →
    rayleigh v x ≤ L k * Fock.sq v) →
  Fock.sq (wedge x y) ≤ 1 + ∑ j ∈ range a, cutWeight b c (j+1) * L (j+1)

lemma positive_part (a b c : ℕ) (D : ℝ) :
    1 + ∑ j ∈ range a, cutWeight b c (j+1) * (D * yang (j+1) (a-(j+1)) (b+c)) =
      D * yang a b c - (D-1) := by
  have he := yang_convolution a b c
  rw [sum_range_succ', cutWeight_zero, one_mul, Nat.sub_zero, yang_choose 0] at he
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, div_one] at he
  rw [← he, mul_add, mul_sum]
  simp_rw [mul_left_comm D (cutWeight b c (_ + 1))]
  ring

theorem Worst.cuts (h : Worst (2*a+1) (2*b+1) (2*c) x y D)
    (k : ℕ) (hk : k ≤ a) (v : State ι) (hv : Degree (2*k) v) :
    rayleigh v x ≤ D * yang k (a-k) (b+c) * Fock.sq v := by
  have hd := h.dim
  have ht := h.controls (2*k) (2*(a-k)+1) (2*(b+c)+1) (by omega)
  rw [Scaled, factor, Nat.mul_div_cancel_left _ (by decide : 0 < 2),
    show (2*(a-k)+1)/2 = a-k by omega, show (2*(b+c)+1)/2 = b+c by omega] at ht
  have hb := (density_iff (mul_nonneg (zero_le_one.trans h.large.le)
    (yang_pos ..).le)).mpr ht
  rw [show 2*k + (2*(a-k)+1) = 2*a+1 by omega] at hb
  simpa only [h.nx, mul_one] using hb v x hv h.dx

theorem Worst.no_fromCuts (h : Worst (2*a+1) (2*b+1) (2*c) x y D) :
    ¬ FromCuts a b c x y := by
  intro hg
  have e := hg (fun k => D * yang k (a-k) (b+c)) (fun k _ hk => h.cuts k hk)
  rw [positive_part, h.sharp, factor, show (2*a+1)/2 = a by omega,
      show (2*b+1)/2 = b by omega, show (2*c)/2 = c by omega] at e
  linarith only [e, h.large]

theorem all_of_hierarchy (he : Fintype.card ι = 2*m) (hn : n ≤ m) (hk : K ≤ 2*n)
    (H : ∀ a b c : ℕ, 1 ≤ a → a ≤ b → 2 ≤ b → 2 ≤ c →
      ∀ x y : State ι, ∀ D, Worst (2*b+1) (2*a+1) (2*c) x y D →
      FromCuts a b c y x ∨ FromCuts b a c x y) :
    DensityBound ι (2*n) K (catalogue m n K) := by
  apply all_of_no_worst he hn hk
  intro p q r hh x y D hw
  unfold Hard at hh
  have hp : p = 2*(p/2)+1 := by omega
  have hq : q = 2*(q/2)+1 := by omega
  have hr : r = 2*(r/2) := by omega
  rw [hp, hq, hr] at hw
  exact (H (q/2) (p/2) (r/2) (by omega) (by omega) (by omega) (by omega)
    x y D hw).elim hw.flip.no_fromCuts hw.no_fromCuts

end
end B26.Color
