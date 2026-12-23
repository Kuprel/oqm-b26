import CanonCode

/-!
# Sums over corners

An encoded array is a sum over corners and one further digit. The corners
that complete to a table correspond to the tables of the grid.
-/

namespace B26.Color
open Finset Polynomial Packed
noncomputable section

lemma place_unplace {p f n : ℕ} : (unplace p f n).place p f = n := by
  simp only [unplace, Corner.place]
  rw [Nat.mod_add_div, Nat.mod_add_div, Nat.mod_add_div]

lemma unplace_mem {p f n : ℕ} (h : n < box p f) : unplace p f n ∈ corners p f := by
  rw [mem_corners]
  have m (a b : ℕ) : a % (b+1) ≤ b := Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos b))
  refine ⟨m _ _, m _ _, m _ _, Nat.le_of_lt_succ ?_⟩
  change n/(p+1)/(f+1)/(f+1) < f+1
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
  refine Nat.div_lt_of_lt_mul (h.trans_le (le_of_eq ?_))
  unfold box
  ring

lemma sum_box {M : Type} [AddCommMonoid M] (p f : ℕ) (F : ℕ → M) :
    ∑ i ∈ range (box p f), F i = ∑ s ∈ corners p f, F (s.place p f) := by
  refine sum_bij' (fun i _ => unplace p f i) (fun s _ => s.place p f) ?_ ?_ ?_ ?_ ?_
  · exact fun i hi => unplace_mem (mem_range.mp hi)
  · intro s hs
    obtain ⟨a,b,c,d⟩ := mem_corners.mp hs
    exact mem_range.mpr (place_lt a b c d)
  · exact fun i _ => place_unplace
  · intro s hs
    obtain ⟨a,b,c,d⟩ := mem_corners.mp hs
    exact unplace_place a b c
  · exact fun i _ => by rw [place_unplace]

lemma form_spread {p f L : ℕ} (φ : Corner → ℕ → ℝ) {g : ℤ[X]} (h : g.natDegree < box p f*L) :
    form (spread p f φ) g = ∑ s ∈ corners p f, ∑ l ∈ range L,
      (g.coeff (s.place p f + box p f*l) : ℝ) * φ s l := by
  rw [form_eq _ _ h, sum_comm]
  clear h
  induction L with
  | zero => simp
  | succ L ih =>
    rw [mul_add, mul_one, sum_range_add, ih, sum_range_succ, sum_box]
    congr 1
    refine sum_congr rfl fun s hs => ?_
    obtain ⟨a,b,c,d⟩ := mem_corners.mp hs
    rw [show box p f*L + s.place p f = s.place p f + box p f*L from add_comm _ _,
      spread_place φ a b c d]

lemma corner_mem {p f m : ℕ} {t : Tab} (h : t ∈ grid p f m) : t.corner ∈ corners p f := by
  have h := Corner.inside_iff.mp (Tab.corner_fits h).1
  rw [mem_corners]
  omega

lemma sum_fits (p f m : ℕ) (G : Tab → ℝ) :
    ∑ s ∈ corners p f, (if s.Fits p f m then G (s.fill p f m) else 0) =
      ∑ t ∈ (grid p f m).toFinset, G t := by
  rw [← sum_filter]
  refine sum_bij' (fun s _ => s.fill p f m) (fun t _ => t.corner) ?_ ?_ ?_ ?_ ?_
  · exact fun s hs => List.mem_toFinset.mpr (Corner.fill_mem (mem_filter.mp hs).2)
  · intro t ht
    have ht := List.mem_toFinset.mp ht
    exact mem_filter.mpr ⟨corner_mem ht,Tab.corner_fits ht⟩
  · exact fun _ _ => rfl
  · exact fun t ht => Tab.fill_corner (List.mem_toFinset.mp ht)
  · exact fun _ _ => rfl

lemma degree_of_range {c : Packed} {g : ℤ[X]} {n : ℕ} (h : Codes c g) (hr : c.inRange n = true)
    (hn : 0 < n) : g.natDegree < n := by
  by_contra k
  have k := not_lt.mp k
  have z := Packed.coeff_zero_of_range h hr k
  have e := leadingCoeff_eq_zero.mp z
  rw [e, natDegree_zero] at k
  omega

/-- Weights of the moved array: the original coefficient at each corner. -/
def cornerWeight (P : Poly Three) (p q f : ℕ) (g : Tab → Tab) (n : ℕ) : ℝ :=
  ∑ t ∈ (grid p p q).toFinset, if (g t).corner.place p f = n then realCoeff P t else 0

lemma sum_cornerWeight {P : Poly Three} {p q f : ℕ} {g : Tab → Tab}
    (hg : ∀ t ∈ grid p p q, (g t).corner ∈ corners p f) (F : Corner → ℝ) :
    ∑ j ∈ corners p f, F j * cornerWeight P p q f g (j.place p f) =
      ∑ t ∈ (grid p p q).toFinset, F (g t).corner * realCoeff P t := by
  simp only [cornerWeight, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun t ht => ?_
  have m := hg t (List.mem_toFinset.mp ht)
  rw [sum_eq_single_of_mem _ m, if_pos rfl]
  intro j hj ne
  rw [if_neg, mul_zero]
  intro e
  obtain ⟨a,b,c,_⟩ := mem_corners.mp hj
  obtain ⟨a',b',c',_⟩ := mem_corners.mp m
  exact ne (Corner.place_inj a' b' c' a b c e).symm

lemma form_cornerWeight {P : Poly Three} {p q f R : ℕ} {g : Tab → Tab}
    (hg : ∀ t ∈ grid p p q, (g t).corner ∈ corners p f) {h : ℤ[X]}
    (hd : h.natDegree < R*box p f) (x : ℝ) :
    form (layer R x (cornerWeight P p q f g)) h = ∑ t ∈ (grid p p q).toFinset,
      slice R x h ((g t).corner.place p f) * realCoeff P t := by
  rw [form_layer h hd, sum_box, sum_cornerWeight hg fun s => slice R x h (s.place p f)]

end
end B26.Color
