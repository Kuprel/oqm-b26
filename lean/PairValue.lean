import PairCode
import GrowingTables

/-!
# The value of an encoded pairing

The weights contain the factorials that were cleared. If the number of
orbitals is large, the factor of the last entry is a falling factorial,
since only finitely many particles are paired with it in the other slots.
-/

namespace B26.Color
open Finset Polynomial Packed

/-- Lengthen the last column of the first slot. -/
lemma growTop_rows (n : ℕ) (t : Tab) : (t.growTop n).v = t.v ∧ (t.growTop n).w = t.w := ⟨rfl,rfl⟩

noncomputable section

def fixWeight (P : Poly Three) (p f m : ℕ) (s : Corner) (_ : ℕ) : ℝ :=
  if s.Fits p f m then ((s.fill p f m).fac : ℝ) * realCoeff P (s.fill p f m) else 0

def growWeight (P : Poly Three) (p f m : ℕ) (s : Corner) (l : ℕ) : ℝ :=
  if s.Fits p f m then (((s.fill p f m).w.c.descFactorial l * (s.fill p f m).dropFac : ℕ) : ℝ) *
    realCoeff P (s.fill p f m) else 0

/-- The factorials cleared from a test. -/
def Tab.topFac (a : Tab) : ℕ := a.u.a.factorial*a.u.b.factorial*(a.v.fac*a.w.fac)

lemma sumWith_congr {α β : Type} [AddMonoid β] {l : List α} {f g : α → β} (h : ∀ i ∈ l, f i = g i) :
    sumWith (·+·) 0 l f = sumWith (·+·) 0 l g := by
  rw [sumWith_add, sumWith_add, List.map_congr_left h]

lemma sumWith_mul_left {α : Type} (l : List α) (f : α → ℝ) (c : ℝ) :
    c * sumWith (·+·) 0 l f = sumWith (·+·) 0 l fun i => c * f i := by
  simp only [sumWith_add, List.sum_map_mul_left]

lemma place_three (p f : ℕ) (x y z : Tab) :
    x.corner.place p f + y.corner.place p f + z.corner.place p f =
      (x+y+z).corner.place p f := by
  simp only [Tab.corner, Corner.place]
  change _ = (x.u.a+y.u.a+z.u.a) + (p+1)*((x.u.b+y.u.b+z.u.b) + (f+1)*((x.v.a+y.v.a+z.v.a) +
    (f+1)*(x.v.b+y.v.b+z.v.b)))
  ring

theorem fixPoly_value {P : Poly Three} {p f m : ℕ} {a b : Tab}
    (ha : a.cols = margins p f m) (hb : b.cols = margins p f m) :
    form (spread p f (fixWeight P p f m)) (fixPoly p f a b) =
      (a.fac : ℝ) * b.fac * gramPair P a b := by
  unfold fixPoly symPoly gramPair
  rw [form_three, sumWith_mul_left]
  refine sumWith_congr (β := ℝ) fun x hx => ?_
  rw [sumWith_mul_left]
  refine sumWith_congr (β := ℝ) fun y hy => ?_
  rw [sumWith_mul_left]
  refine sumWith_congr (β := ℝ) fun z hz => ?_
  have ht := entry_mem_grid ha hb hx hy hz
  have hs := Tab.corner_fits ht
  have hf := Tab.fill_corner ht
  have hi := Corner.inside_iff.mp hs.1
  rw [show x.corner.place p f + 0*x.w.c + (y.corner.place p f + 0*y.w.c) +
      (z.corner.place p f + 0*z.w.c) = (x+y+z).corner.place p f + box p f * 0 by
    rw [← place_three]; ring,
    spread_place _ (by omega) (by omega) (by omega) (by omega), fixWeight, if_pos hs, hf]
  have dx := Nat.div_mul_cancel (fac_dvd hx)
  have dy := Nat.div_mul_cancel (fac_dvd hy)
  have dz := Nat.div_mul_cancel (fac_dvd hz)
  have m := mixN_fac x y z
  have px : (x.fac : ℝ) ≠ 0 := by exact_mod_cast x.fac_pos.ne'
  have py : (y.fac : ℝ) ≠ 0 := by exact_mod_cast y.fac_pos.ne'
  have pz : (z.fac : ℝ) ≠ 0 := by exact_mod_cast z.fac_pos.ne'
  have dx' : (((a.u.fac*b.u.fac/x.fac : ℕ) : ℤ) : ℝ) * x.fac = a.u.fac*b.u.fac := by
    exact_mod_cast dx
  have dy' : (((a.v.fac*b.v.fac/y.fac : ℕ) : ℤ) : ℝ) * y.fac = a.v.fac*b.v.fac := by
    exact_mod_cast dy
  have dz' : (((a.w.fac*b.w.fac/z.fac : ℕ) : ℤ) : ℝ) * z.fac = a.w.fac*b.w.fac := by
    exact_mod_cast dz
  have m' : (mixN x y z : ℝ) * (x.fac*y.fac*z.fac) = (x+y+z).fac := by exact_mod_cast m
  have e : (a.fac : ℝ) * b.fac = (a.u.fac*b.u.fac) * (a.v.fac*b.v.fac) * (a.w.fac*b.w.fac) := by
    simp only [Tab.fac]
    push_cast
    ring
  rw [e, ← dx', ← dy', ← dz', ← m']
  ring

/-- Tables with a large last entry, by their first two rows and columns. -/
lemma sum_growing_all {r s : Row} {R S : ℕ} (ht : r.a+r.b+R = s.a+s.b+S) (f : Tab → ℝ) :
    sumWith (·+·) 0 (tables ⟨r.a,r.b,R⟩ ⟨s.a,s.b,S⟩) f =
      sumWith (·+·) 0 (tables ⟨r.a,r.b,s.a+s.b⟩ ⟨s.a,s.b,r.a+r.b⟩) fun x =>
        if x.w.a+x.w.b ≤ R then f ⟨x.u,x.v,⟨x.w.a,x.w.b,R-(x.w.a+x.w.b)⟩⟩ else 0 := by
  rw [sumWith_tables, sumWith_tables, ← sum_filter]
  have mem {t : Tab} {a b : Row} : t ∈ (tables a b).toFinset ↔
      (t.u.a+t.u.b+t.u.c = a.a ∧ t.v.a+t.v.b+t.v.c = a.b ∧ t.w.a+t.w.b+t.w.c = a.c) ∧
      (t.u.a+t.v.a+t.w.a = b.a ∧ t.u.b+t.v.b+t.w.b = b.b ∧ t.u.c+t.v.c+t.w.c = b.c) := by
    rw [List.mem_toFinset, mem_tables]
    constructor
    · rintro ⟨h,k⟩
      exact ⟨⟨congrArg Row.a h,congrArg Row.b h,congrArg Row.c h⟩,
        ⟨congrArg Row.a k,congrArg Row.b k,congrArg Row.c k⟩⟩
    · rintro ⟨⟨a,b,c⟩,⟨d,e,f⟩⟩
      exact ⟨Row.ext a b c, Row.ext d e f⟩
  refine sum_bij' (fun x _ => ⟨x.u,x.v,⟨x.w.a,x.w.b,s.a+s.b-(x.w.a+x.w.b)⟩⟩)
    (fun x _ => ⟨x.u,x.v,⟨x.w.a,x.w.b,R-(x.w.a+x.w.b)⟩⟩) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [mem] at hx
    rw [mem_filter, mem]
    dsimp only at hx ⊢
    omega
  · intro x hx
    rw [mem_filter, mem] at hx
    rw [mem]
    dsimp only at hx ⊢
    omega
  · intro x hx
    rw [mem] at hx
    dsimp only at hx ⊢
    exact Tab.ext rfl rfl (Row.ext rfl rfl (by dsimp only; omega))
  · intro x hx
    rw [mem_filter, mem] at hx
    dsimp only at hx ⊢
    exact Tab.ext rfl rfl (Row.ext rfl rfl (by dsimp only; omega))
  · intro x hx
    rw [mem] at hx
    dsimp only at hx ⊢
    exact congrArg f (Tab.ext rfl rfl (Row.ext rfl rfl (by dsimp only; omega)))

theorem growPoly_value {P : Poly Three} {p f m n : ℕ} {a b : Tab}
    (ha : (a.growTop n).cols = margins p f m) (hb : (b.growTop n).cols = margins p f m)
    (hab : a.rows = b.rows) :
    form (spread p f (growWeight P p f m)) (growPoly p f a b) =
      (a.topFac : ℝ) * b.topFac * gramPair P (a.growTop n) (b.growTop n) := by
  have a1 : a.u.a+a.v.a+a.w.a = p := congrArg Row.a ha
  have a2 : a.u.b+a.v.b+a.w.b = f := congrArg Row.b ha
  have a3 : a.u.c+n+a.v.c+a.w.c = m := congrArg Row.c ha
  have b1 : b.u.a+b.v.a+b.w.a = p := congrArg Row.a hb
  have b2 : b.u.b+b.v.b+b.w.b = f := congrArg Row.b hb
  have b3 : b.u.c+n+b.v.c+b.w.c = m := congrArg Row.c hb
  have r1 : a.u.a+a.u.b+a.u.c = b.u.a+b.u.b+b.u.c := congrArg Row.a hab
  unfold growPoly symPoly topPoly gramPair
  change _ = _ * sumWith (·+·) 0 (tables ⟨a.u.a,a.u.b,a.u.c+n⟩ ⟨b.u.a,b.u.b,b.u.c+n⟩) fun x =>
    sumWith (·+·) 0 (tables a.v b.v) fun y => sumWith (·+·) 0 (tables a.w b.w) fun z =>
      (mixN x y z : ℝ) * realCoeff P (x+y+z)
  rw [form_three, sum_growing_all (r := a.u) (s := b.u) (R := a.u.c+n) (S := b.u.c+n) (by omega),
    sumWith_mul_left]
  refine sumWith_congr (β := ℝ) fun x hx => ?_
  obtain ⟨xr,xc⟩ := mem_tables.mp hx
  have x1 : x.u.a+x.u.b+x.u.c = a.u.a := congrArg Row.a xr
  have x2 : x.v.a+x.v.b+x.v.c = a.u.b := congrArg Row.b xr
  have x3 : x.w.a+x.w.b+x.w.c = b.u.a+b.u.b := congrArg Row.c xr
  have x4 : x.u.a+x.v.a+x.w.a = b.u.a := congrArg Row.a xc
  have x5 : x.u.b+x.v.b+x.w.b = b.u.b := congrArg Row.b xc
  have x6 : x.u.c+x.v.c+x.w.c = a.u.a+a.u.b := congrArg Row.c xc
  have small : ∀ y ∈ tables a.v b.v, ∀ z ∈ tables a.w b.w,
      (y.u.a+y.v.a+y.w.a = b.v.a ∧ y.u.b+y.v.b+y.w.b = b.v.b ∧ y.w.a+y.w.b+y.w.c = a.v.c ∧
        y.u.a+y.u.b+y.u.c = a.v.a ∧ y.v.a+y.v.b+y.v.c = a.v.b) ∧
      (z.u.a+z.v.a+z.w.a = b.w.a ∧ z.u.b+z.v.b+z.w.b = b.w.b ∧ z.w.a+z.w.b+z.w.c = a.w.c ∧
        z.u.a+z.u.b+z.u.c = a.w.a ∧ z.v.a+z.v.b+z.v.c = a.w.b) := by
    intro y hy z hz
    obtain ⟨yr,yc⟩ := mem_tables.mp hy
    obtain ⟨zr,zc⟩ := mem_tables.mp hz
    exact ⟨⟨congrArg Row.a yc,congrArg Row.b yc,congrArg Row.c yr,congrArg Row.a yr,
      congrArg Row.b yr⟩,⟨congrArg Row.a zc,congrArg Row.b zc,congrArg Row.c zr,congrArg Row.a zr,
      congrArg Row.b zr⟩⟩
  have loc : ∀ y ∈ tables a.v b.v, ∀ z ∈ tables a.w b.w,
      spread p f (growWeight P p f m) (x.corner.place p f + (y.corner.place p f + box p f*y.w.c) +
        (z.corner.place p f + box p f*z.w.c)) =
        growWeight P p f m (x+y+z).corner (y.w.c+z.w.c) := by
    intro y hy z hz
    obtain ⟨⟨y1,y2,y3,y4,y5⟩,⟨z1,z2,z3,z4,z5⟩⟩ := small y hy z hz
    rw [show x.corner.place p f + (y.corner.place p f + box p f*y.w.c) +
        (z.corner.place p f + box p f*z.w.c) =
        (x+y+z).corner.place p f + box p f*(y.w.c+z.w.c) by rw [← place_three]; ring]
    apply spread_place
    · change x.u.a+y.u.a+z.u.a ≤ p; omega
    · change x.u.b+y.u.b+z.u.b ≤ f; omega
    · change x.v.a+y.v.a+z.v.a ≤ f; omega
    · change x.v.b+y.v.b+z.v.b ≤ f; omega
  by_cases hx' : x.w.a+x.w.b ≤ a.u.c+n
  · rw [if_pos hx', sumWith_mul_left]
    refine sumWith_congr (β := ℝ) fun y hy => ?_
    rw [sumWith_mul_left]
    refine sumWith_congr (β := ℝ) fun z hz => ?_
    rw [loc y hy z hz]
    obtain ⟨⟨y1,y2,y3,y4,y5⟩,⟨z1,z2,z3,z4,z5⟩⟩ := small y hy z hz
    set X : Tab := ⟨x.u,x.v,⟨x.w.a,x.w.b,a.u.c+n-(x.w.a+x.w.b)⟩⟩ with hX
    have hXm : X ∈ tables (a.growTop n).u (b.growTop n).u := by
      rw [mem_tables]
      refine ⟨Row.ext x1 x2 ?_, Row.ext x4 x5 ?_⟩
      · change x.w.a+x.w.b+(a.u.c+n-(x.w.a+x.w.b)) = a.u.c+n
        omega
      · change x.u.c+x.v.c+(a.u.c+n-(x.w.a+x.w.b)) = b.u.c+n
        omega
    have ht := entry_mem_grid ha hb hXm hy hz
    have hs := Tab.corner_fits ht
    have hf := Tab.fill_corner ht
    have hc : (x+y+z).corner = (X+y+z).corner := rfl
    rw [hc, growWeight, if_pos hs, hf]
    have dx := Nat.div_mul_cancel (dropFac_dvd hx)
    have dy := Nat.div_mul_cancel (fac_dvd hy)
    have dz := Nat.div_mul_cancel (fac_dvd hz)
    have m0 := mixN_fac X y z
    have last : (X+y+z).w.c = X.w.c+(y.w.c+z.w.c) := by
      change X.w.c+y.w.c+z.w.c = _
      omega
    have fall : X.w.c.factorial * (X+y+z).w.c.descFactorial (y.w.c+z.w.c) =
        (X+y+z).w.c.factorial := by
      have e := Nat.factorial_mul_descFactorial (n := (X+y+z).w.c) (k := y.w.c+z.w.c)
        (by omega)
      rwa [show (X+y+z).w.c-(y.w.c+z.w.c) = X.w.c by omega] at e
    rw [Tab.fac_dropFac X, Tab.fac_dropFac (X+y+z), ← fall] at m0
    have drop : X.dropFac = x.dropFac := rfl
    rw [drop] at m0
    have key : mixN X y z * (x.dropFac*(y.fac*z.fac)) =
        (X+y+z).w.c.descFactorial (y.w.c+z.w.c) * (X+y+z).dropFac := by
      apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos X.w.c)
      calc
        _ = mixN X y z * (x.dropFac * X.w.c.factorial * y.fac * z.fac) := by ring
        _ = _ := by rw [m0]; ring
    have dx' : ((((a.u.a.factorial*a.u.b.factorial)*(b.u.a.factorial*b.u.b.factorial)/x.dropFac
        : ℕ) : ℤ) : ℝ) * x.dropFac = a.u.a.factorial*a.u.b.factorial*
        (b.u.a.factorial*b.u.b.factorial) := by exact_mod_cast dx
    have dy' : (((a.v.fac*b.v.fac/y.fac : ℕ) : ℤ) : ℝ) * y.fac = a.v.fac*b.v.fac := by
      exact_mod_cast dy
    have dz' : (((a.w.fac*b.w.fac/z.fac : ℕ) : ℤ) : ℝ) * z.fac = a.w.fac*b.w.fac := by
      exact_mod_cast dz
    have key' : (mixN X y z : ℝ) * (x.dropFac*(y.fac*z.fac)) =
        (((X+y+z).w.c.descFactorial (y.w.c+z.w.c) * (X+y+z).dropFac : ℕ) : ℝ) := by
      exact_mod_cast key
    have e : (a.topFac : ℝ) * b.topFac = (a.u.a.factorial*a.u.b.factorial*
        (b.u.a.factorial*b.u.b.factorial)) * (a.v.fac*b.v.fac) * (a.w.fac*b.w.fac) := by
      simp only [Tab.topFac]
      push_cast
      ring
    change _ = _ * ((mixN X y z : ℝ) * realCoeff P (X+y+z))
    rw [e, ← dx', ← dy', ← dz', ← key']
    ring
  · rw [if_neg hx', mul_zero]
    have z0 {α : Type} (l : List α) : sumWith (·+·) 0 l (fun _ => (0:ℝ)) = 0 := by
      rw [sumWith_add]; simp
    refine (sumWith_congr (β := ℝ) (g := fun _ => 0) fun y hy => ?_).trans (z0 _)
    refine (sumWith_congr (β := ℝ) (g := fun _ => 0) fun z hz => ?_).trans (z0 _)
    rw [loc y hy z hz]
    obtain ⟨⟨y1,y2,y3,y4,y5⟩,⟨z1,z2,z3,z4,z5⟩⟩ := small y hy z hz
    rw [growWeight]
    split
    next hs =>
      have hs' := hs.2
      have hi := Corner.inside_iff.mp hs.1
      have l : ((x+y+z).corner.fill p f m).w.c < y.w.c+z.w.c := by
        change m-(p-(x.u.a+y.u.a+z.u.a)-(x.u.b+y.u.b+z.u.b))-
          (f-(x.v.a+y.v.a+z.v.a)-(x.v.b+y.v.b+z.v.b)) < _
        change p+f ≤ m+((x.u.a+y.u.a+z.u.a)+(x.u.b+y.u.b+z.u.b)+(x.v.a+y.v.a+z.v.a)+
          (x.v.b+y.v.b+z.v.b)) at hs'
        change (x.u.a+y.u.a+z.u.a)+(x.u.b+y.u.b+z.u.b) ≤ p ∧
          (x.v.a+y.v.a+z.v.a)+(x.v.b+y.v.b+z.v.b) ≤ f ∧
          (x.u.a+y.u.a+z.u.a)+(x.v.a+y.v.a+z.v.a) ≤ p ∧
          (x.u.b+y.u.b+z.u.b)+(x.v.b+y.v.b+z.v.b) ≤ f at hi
        omega
      rw [Nat.descFactorial_of_lt l, zero_mul, Nat.cast_zero, zero_mul, mul_zero]
    next => rw [mul_zero]

end
end B26.Color
