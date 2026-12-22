import B26.PairEnergy
import B26.Hierarchy

/-! A shared estimate for the three maps adding the same two-form. -/
namespace B26.Color.PairEnergy
open Finset B26.Fock
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι] {v x y : State ι} {p q a b c n : ℕ}

theorem derivative_bound (hv : Degree p v) (hx : Degree q x) (hp : 0 < p) :
    (p:ℝ)^2 * Fock.sq (wedge v x) ≤
      ((p:ℝ)+q) * ∑ i, Fock.sq (wedge (ann i v) x) := by
  let w := wedge v x
  let u := fun i => wedge (ann i v) x
  have ht : ∑ i, ip (u i) (ann i w) = (p:ℝ) * Fock.sq w := by
    simp only [u,← adjoint,← cre_wedge_l]
    rw [← ip_sum,← wedge_lsum,number hv,wedge_singleL,ip_smul]
    rfl
  have hs : ∑ i, Fock.sq (ann i w) = ((p:ℝ)+q) * Fock.sq w := by
    simpa only [Nat.cast_add] using ann_trace (wedge_deg hv hx)
  have h := sum_nonneg (s:=univ) (fun i _ =>
    sq_nn ((-((p:ℝ)+q)) • u i + (p:ℝ) • ann i w))
  simp only [sq_expand,ip_comm (u _) (_ • _),ip_smul,ip_comm (ann _ w),sq_scale,
    sum_add_distrib,← sum_mul,← mul_sum,ht,hs] at h
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  apply le_of_mul_le_mul_left _ (show 0 < (p:ℝ)+q by positivity)
  change _ * _ ≤ _ * (_ * (∑ i, Fock.sq (u i)))
  change ((p:ℝ)+q) * ((p:ℝ)^2 * Fock.sq w) ≤ _
  linarith only [h]

lemma creation_all (hv : Degree 2 v) (hx : Degree p x) :
    4 * Fock.sq (wedge v x) ≤ ((p:ℝ)+2) *
      (2 * Fock.sq v * Fock.sq x - cutOverlap x v) := by
  have h := derivative_bound hv hx (by decide)
  rw [trace_two hv] at h
  norm_num at h
  rw [show 2 * Fock.sq v * Fock.sq x - cutOverlap x v =
      Fock.sq v * Fock.sq x + Fock.sq (wedge v x) - Fock.sq (rightCut v x) by
      rw [two_order hv];ring, add_comm (p:ℝ)]
  exact h

lemma share (hd : Fintype.card ι = 2*n) (hv : Degree 2 v)
    (hx : Degree p x) (nx : Fock.sq x = 1) (ha : p/2 = a) :
    Fock.sq (wedge v x) / ((a:ℝ)+1) ≤ Fock.sq v - cutOverlap x v / 2 := by
  apply (div_le_iff₀ (by positivity : 0 < (a:ℝ)+1)).mpr
  by_cases hp : p%2 = 1
  · have e : (p:ℝ) = 2*a+1 := by exact_mod_cast (show p=2*a+1 by omega)
    have h := creation hd hv hx hp
    rw [nx,e] at h
    linarith only [h]
  · have e : (p:ℝ) = 2*a := by exact_mod_cast (show p=2*a by omega)
    have h := creation_all hv hx
    rw [nx,e] at h
    linarith only [h]

end
end B26.Color.PairEnergy

namespace B26.Color
open Finset B26.Fock
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι]
variable {x y v : State ι} {p q r a b c n : ℕ} {D : ℝ}

theorem Worst.shared_pair (h : Worst p (q+1) (r+1) x y D)
    (hd : Fintype.card ι = 2*n) (hv : Degree 2 v)
    (ha : p/2 = a) (hb : (q+1)/2 = b) (hc : (r+1)/2 = c) :
    Fock.sq (wedge v x) / ((a:ℝ)+1) +
    Fock.sq (wedge v y) / ((b:ℝ)+1) +
    Fock.sq (wedge v (third x y)) / ((c:ℝ)+1) ≤ 2 * Fock.sq v := by
  have A := PairEnergy.share hd hv h.dx h.nx ha
  have B := PairEnergy.share hd hv h.dy h.ny hb
  have C := PairEnergy.share hd hv h.rotate.dy h.rotate.ny hc
  linarith only [A,B,C,h.pair_moments hv]

end
end B26.Color

/-! The even slot at a maximal ratio inherits the smaller pair count of the odd slots. -/
namespace B26.Color
open Finset B26.Fock
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι] {x y v : State ι}
variable {a b c k m n K : ℕ} {D : ℝ}

theorem residual_eq (v x : State ι) : Fock.residual v x = rightCut v x := by
  have eq (u : State ι) : ip u (Fock.residual v x) = ip u (rightCut v x) := by
    rw [← residual_pairing,cut_adjoint]
  let u := (-1:ℝ) • rightCut v x + Fock.residual v x
  have hz : Fock.sq u = 0 := by
    change ip ((-1:ℝ) • rightCut v x + Fock.residual v x) u = 0
    rw [ip_add,ip_smul,ip_comm _ u,ip_comm _ u,eq]
    ring
  rw [sq_zero_iff] at hz
  rw [show u = (-1:ℝ) • rightCut v x + Fock.residual v x from rfl,neg_one_smul,add_comm,
    ← sub_eq_add_neg,sub_eq_zero] at hz
  exact hz

theorem yang_transfer (a b c k : ℕ) (hk : k ≤ c) :
    yang (c-k) b (a+k) * yang k a (b+c-k) =
      yang a b c * yang k (c-k) (a+b) := by
  unfold yang
  rw [show c-k+b = b+c-k by omega,show c-k+(a+k) = a+c by omega,
    show b+(a+k) = a+b+k by omega,show b+c-k+(a+k)=a+b+c by omega,
    show k+a = a+k by omega,show k+(b+c-k)=b+c by omega,
    show a+(b+c-k)=a+b+c-k by omega,show a+k+(b+c-k)=a+b+c by omega,
    show k+(c-k) = c by omega,show k+(a+b)=a+b+k by omega,
    show c-k+(a+b)=a+b+c-k by omega,show c+(a+b)=a+b+c by omega]
  have t := fun i => (fac_pos i).ne'
  field_simp [t]

end
end B26.Color

namespace B26.Color
open Finset B26.Fock
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι] {x y v : State ι}
variable {a b c k m n K : ℕ} {D E : ℝ}

lemma Worst.even_cut_of (h : Worst (2*b+1) (2*a+1) (2*c) x y D)
    (hv : Degree (2*k) v) (hk : k ≤ c)
    (hB : Bound ι (2*k) (2*a+1) (E * yang k a (b+c-k))) :
    rayleigh v (third x y) ≤ E * yang k (c-k) (a+b) * Fock.sq v := by
  have ht := h.rotate.flip.cut_bound hv (by omega)
  simp only [factor,show 2*c/2 = c by omega,show (2*a+1)/2 = a by omega,
    show (2*b+1)/2 = b by omega,show (2*c-2*k)/2 = c-k by omega,
    show (2*a+1+2*k)/2 = a+k by omega] at ht
  rw [yang_cycle c a b,swap_energy h.dy hv] at ht
  have hb := hB v y hv h.dy
  rw [h.ny,mul_one] at hb
  have he := ht.trans (mul_le_mul_of_nonneg_left hb (yang_pos ..).le)
  rw [rayleigh,residual_eq]
  apply le_of_mul_le_mul_left _ (yang_pos a b c)
  refine he.trans_eq ?_
  rw [← mul_assoc, mul_left_comm _ E, yang_transfer _ _ _ _ hk]
  ring

theorem Worst.even_cuts (h : Worst (2*b+1) (2*a+1) (2*c) x y D)
    (hv : Degree (2*k) v) (hk : k ≤ c) :
    rayleigh v (third x y) ≤ D * yang k (c-k) (a+b) * Fock.sq v := by
  apply h.even_cut_of hv hk
  have hd := h.dim
  have ht := h.controls (2*k) (2*a+1) (2*(b+c-k)+1) (by omega)
  rwa [Scaled,factor,show 2*k/2=k by omega,show (2*a+1)/2=a by omega,
    show (2*(b+c-k)+1)/2=b+c-k by omega] at ht

theorem Worst.even_pair (h : Worst (2*b+1) (2*a+1) (2*c) x y D)
    (hv : Degree 2 v) (hc : 1 ≤ c) :
    rayleigh v (third x y) ≤ yang 1 (c-1) (a+b) * Fock.sq v := by
  have hd := h.dim
  have hb := pair_any (ι:=ι) (p:=2*a+1) (q:=2*(b+c-1)+1) (by omega) (by omega)
  rw [show (2*a+1)/2=a by omega,show (2*(b+c-1)+1)/2=b+c-1 by omega] at hb
  simpa only [one_mul] using h.even_cut_of (E:=1) hv hc (by rwa [one_mul])

end
end B26.Color

namespace B26.Color
open Finset B26.Fock
noncomputable section
variable {ι : Type} [LinearOrder ι] [Fintype ι] {x y v : State ι}
variable {a b c k m n K : ℕ} {D : ℝ}

theorem Worst.no_even_hierarchy (h : Worst (2*b+1) (2*a+1) (2*c) x y D) :
    ¬ FromCuts c a b (third x y) y := by
  intro hg
  have e := hg (fun k => D * yang k (c-k) (a+b)) (fun _ _ hk _ hv => h.even_cuts hv hk)
  rw [positive_part,swap_energy h.rotate.dy h.dy,h.toMaximizes.third_sq h.dim,
    h.sharp,factor,show (2*a+1)/2=a by omega,show (2*b+1)/2=b by omega,
    show 2*c/2=c by omega,yang_swap b a c, yang_cycle c a b] at e
  linarith only [e,h.large]

theorem all_of_any_hierarchy (he : Fintype.card ι = 2*m) (hn : n ≤ m) (hk : K ≤ 2*n)
    (H : ∀ a b c : ℕ, 2 ≤ a → a ≤ b → 2 ≤ c →
      ∀ x y : State ι, ∀ D, Worst (2*b+1) (2*a+1) (2*c) x y D →
        FromCuts a b c y x ∨ FromCuts b a c x y ∨ FromCuts c a b (third x y) y) :
    DensityBound ι (2*n) K (catalogue m n K) := by
  apply all_of_five he hn hk
  intro a b c ha hb hc x y D hw
  rcases H a b c ha hb hc x y D hw with h|h|h
  · exact hw.flip.no_fromCuts h
  · exact hw.no_fromCuts h
  · exact hw.no_even_hierarchy h

end
end B26.Color
