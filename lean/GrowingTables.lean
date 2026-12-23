import SizeCode
import Corner

/-!
# Tables whose last entry grows with the number of orbitals

After particle–hole complementation one margin contains the number of
holes. Only the last entry of a table depends on it. Each other slot of
a test has at most one particle in that color, so the multinomial factor
of the last entry is at most linear in the number of orbitals.
-/

namespace B26.Color
open Finset

/-- Lengthen the last entry of the first or of the last row. -/
def Tab.growTop (n : ℕ) (t : Tab) : Tab := ⟨⟨t.u.a,t.u.b,t.u.c+n⟩,t.v,t.w⟩
def Tab.growLast (n : ℕ) (t : Tab) : Tab := ⟨t.u,t.v,⟨t.w.a,t.w.b,t.w.c+n⟩⟩
def Tab.dropLast (t : Tab) : Tab := ⟨t.u,t.v,⟨t.w.a,t.w.b,0⟩⟩

@[simp] lemma Tab.growLast_number (n : ℕ) (t : Tab) : (t.growLast n).number = t.number := rfl
@[simp] lemma Tab.growLast_corner (n : ℕ) (t : Tab) :
    (t.growLast n).cornerSize = t.cornerSize := rfl
@[simp] lemma Tab.growLast_binom (n : ℕ) (t s : Tab) : t.binom (s.growLast n) = t.binom s := rfl

lemma Tab.mem_grid {t : Tab} {f d : ℕ} : t ∈ grid 5 f d ↔
    (t.u.a+t.u.b+t.u.c = 5 ∧ t.v.a+t.v.b+t.v.c = f ∧ t.w.a+t.w.b+t.w.c = d) ∧
    (t.u.a+t.v.a+t.w.a = 5 ∧ t.u.b+t.v.b+t.w.b = f ∧ t.u.c+t.v.c+t.w.c = d) := by
  rw [grid, mem_tables]
  constructor
  · rintro ⟨h,k⟩
    exact ⟨⟨congrArg Row.a h,congrArg Row.b h,congrArg Row.c h⟩,
      ⟨congrArg Row.a k,congrArg Row.b k,congrArg Row.c k⟩⟩
  · rintro ⟨⟨a,b,c⟩,⟨d,e,f⟩⟩
    exact ⟨Row.ext a b c, Row.ext d e f⟩

lemma Tab.growLast_grid {t : Tab} {f d : ℕ} (h : t ∈ grid 5 f d) (n : ℕ) :
    t.growLast n ∈ grid 5 f (d+n) := by
  rw [mem_grid] at h ⊢
  simp only [growLast]
  omega

lemma Tab.number_small {t : Tab} {f d : ℕ} (hf : f ≤ 7) (h : t ∈ grid 5 f d) :
    t.number < 756 := by
  have r := (mem_tables.mp h).1
  have a := t.u.number_bound
  have b := t.v.number_bound
  rw [show t.u.size = 5 from congrArg Row.a r] at a
  rw [show t.v.size = f from congrArg Row.b r] at b
  have c : (f+1)*(f+2) ≤ 8*9 := Nat.mul_le_mul (by omega) (by omega)
  unfold number
  rw [show t.u.size = 5 from congrArg Row.a r]
  omega

lemma mixN_fac (x y z : Tab) :
    mixN x y z * (x.fac * y.fac * z.fac) = (x+y+z).fac := by
  simpa only [Tab.fac_weight] using mixN_mul x y z

lemma Tab.fac_pos (t : Tab) : 0 < t.fac := by
  rw [fac_weight]
  exact weight_pos _

lemma Tab.fac_drop (t : Tab) : t.fac = t.dropLast.fac * t.w.c.factorial := by
  simp [fac, dropLast, Row.fac, mul_assoc]

/-- The last cell contributes one, or the total last entry. -/
lemma mixN_last (x y z : Tab) (h : y.w.c + z.w.c ≤ 1) :
    mixN x y z = mixN x.dropLast y z *
      (if y.w.c + z.w.c = 0 then 1 else (x+y+z).w.c) := by
  have a := mixN_fac x y z
  have b := mixN_fac x.dropLast y z
  have px := x.fac_pos
  have py := y.fac_pos
  have pz := z.fac_pos
  have e : (x+y+z).fac = (x.dropLast+y+z).fac *
      (x.w.c.factorial * (if y.w.c + z.w.c = 0 then 1 else (x+y+z).w.c)) := by
    rw [Tab.fac_drop (x+y+z), Tab.fac_drop (x.dropLast+y+z)]
    have d : (x+y+z).dropLast = (x.dropLast+y+z).dropLast := rfl
    have c1 : (x+y+z).w.c = x.w.c + (y.w.c + z.w.c) := by
      change x.w.c + y.w.c + z.w.c = _
      omega
    have c2 : (x.dropLast+y+z).w.c = y.w.c + z.w.c := by
      change 0 + y.w.c + z.w.c = _
      omega
    rw [d, c1, c2]
    rcases (show y.w.c + z.w.c = 0 ∨ y.w.c + z.w.c = 1 by omega) with k|k
    · simp [k]
    · simp [k, Nat.factorial_succ, mul_comm]
  apply Nat.eq_of_mul_eq_mul_right (show 0 < x.fac*y.fac*z.fac by positivity)
  rw [a, e, ← b, x.fac_drop]
  ring

/-- Tables with a large last entry correspond to tables with a small one. -/
lemma sum_growing {r s : Row} {R S : ℕ} (hr : s.a+s.b ≤ R)
    (ht : r.a+r.b+R = s.a+s.b+S) (f : Tab → ℝ) :
    sumWith (·+·) 0 (tables ⟨r.a,r.b,R⟩ ⟨s.a,s.b,S⟩) f =
      sumWith (·+·) 0 (tables ⟨r.a,r.b,s.a+s.b⟩ ⟨s.a,s.b,r.a+r.b⟩)
        fun x => f ⟨x.u,x.v,⟨x.w.a,x.w.b,R-(x.w.a+x.w.b)⟩⟩ := by
  rw [sumWith_tables, sumWith_tables]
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
    rw [mem] at hx ⊢
    dsimp only at hx ⊢
    omega
  · intro x hx
    rw [mem] at hx ⊢
    dsimp only at hx ⊢
    omega
  · intro x hx
    rw [mem] at hx
    dsimp only at hx ⊢
    exact Tab.ext rfl rfl (Row.ext rfl rfl (by dsimp only; omega))
  · intro x hx
    rw [mem] at hx
    dsimp only at hx ⊢
    exact Tab.ext rfl rfl (Row.ext rfl rfl (by dsimp only; omega))
  · intro x hx
    rw [mem] at hx
    dsimp only at hx ⊢
    exact congrArg f (Tab.ext rfl rfl (Row.ext rfl rfl (by dsimp only; omega)))

/-- The last entry of a table is 2n plus the size of its corner plus the
constant e, which is determined by the margins. -/
def growCell (e : ℤ) (x y z : Tab) : Packed :=
  let m : ℤ := mixT x.dropLast y z
  let s := x+y+z
  if y.w.c+z.w.c = 0 then Packed.term s.number m
  else Packed.zmul ((e+(s.cornerSize : ℕ)) * m) (Packed.term s.number 1) +
    Packed.shift (Packed.zmul (2*m) (Packed.term s.number 1))

/-- The pairing of two tests, linear in the number of orbitals. -/
def growPair (e : ℤ) (a b : Tab) : Packed :=
  sumWith (·+·) 0 (tables ⟨a.u.a,a.u.b,b.u.a+b.u.b⟩ ⟨b.u.a,b.u.b,a.u.a+a.u.b⟩) fun x =>
    sumWith (·+·) 0 (tables a.v b.v) fun y =>
      sumWith (·+·) 0 (tables a.w b.w) fun z => growCell e x y z

/-- Conditions on the test at the smallest size. -/
def growable (f d : ℕ) (a : Tab) : Bool :=
  decide (a.cols = margins 5 f d ∧ a.u.a+a.u.b ≤ 8 ∧ 8 ≤ a.u.c ∧ a.v.c+a.w.c ≤ 1)

lemma growable_cols {f d : ℕ} {a : Tab} (h : growable f d a = true) {n : ℕ} :
    (a.growTop n).cols = margins 5 f (d+n) := by
  obtain ⟨c,_,_⟩ := of_decide_eq_true h
  have e : a.u.c+a.v.c+a.w.c = d := congrArg Row.c c
  have f : a.u.a+a.v.a+a.w.a = 5 := congrArg Row.a c
  have g := congrArg Row.b c
  exact Row.ext f g
    (by change a.u.c+n+a.v.c+a.w.c = d+n; omega)

theorem growPair_rep {P : Poly Three} {w : ℕ → ℝ} {n f d : ℕ} {e : ℤ} (he : (d:ℤ) = 5+f+e)
    (hw : Coordinates 5 f (d+2*n) P w) (hs : Packed.Steps n w) {a b : Tab}
    (ha : growable f d a = true) (hb : growable f d b = true) (hab : a.rows = b.rows) :
    Packed.Represents w (growPair e a b)
      (gramPair P (a.growTop (2*n)) (b.growTop (2*n))) := by
  obtain ⟨ca,ka,la,da⟩ := of_decide_eq_true ha
  obtain ⟨cb,kb,lb,db⟩ := of_decide_eq_true hb
  have a3 : a.u.c+a.v.c+a.w.c = d := congrArg Row.c ca
  have b3 : b.u.c+b.v.c+b.w.c = d := congrArg Row.c cb
  have r1 : a.u.a+a.u.b+a.u.c = b.u.a+b.u.b+b.u.c := congrArg Row.a hab
  have cga := growable_cols ha (n := 2*n)
  have cgb := growable_cols hb (n := 2*n)
  unfold gramPair growPair
  have big := sum_growing (r := a.u) (s := b.u) (R := a.u.c+2*n) (S := b.u.c+2*n)
    (by omega) (by omega) (fun x => sumWith (·+·) 0 (tables a.v b.v) fun y =>
      sumWith (·+·) 0 (tables a.w b.w) fun z => (mixN x y z : ℝ) * realCoeff P (x+y+z))
  change Packed.Represents w _ (sumWith (·+·) 0
    (tables ⟨a.u.a,a.u.b,a.u.c+2*n⟩ ⟨b.u.a,b.u.b,b.u.c+2*n⟩) _)
  rw [show (fun x => sumWith (·+·) 0 (tables (a.growTop (2*n)).v (b.growTop (2*n)).v) fun y =>
      sumWith (·+·) 0 (tables (a.growTop (2*n)).w (b.growTop (2*n)).w) fun z =>
        (mixN x y z : ℝ) * realCoeff P (x+y+z)) = (fun x =>
      sumWith (·+·) 0 (tables a.v b.v) fun y =>
      sumWith (·+·) 0 (tables a.w b.w) fun z => (mixN x y z : ℝ) * realCoeff P (x+y+z)) from rfl,
    big]
  refine Packed.sumWith_rep fun x hx => Packed.sumWith_rep fun y hy =>
    Packed.sumWith_rep fun z hz => ?_
  obtain ⟨xr,xc⟩ := mem_tables.mp hx
  obtain ⟨yr,yc⟩ := mem_tables.mp hy
  obtain ⟨zr,zc⟩ := mem_tables.mp hz
  have x1 : x.u.a+x.u.b+x.u.c = a.u.a := congrArg Row.a xr
  have x2 : x.v.a+x.v.b+x.v.c = a.u.b := congrArg Row.b xr
  have x3 : x.w.a+x.w.b+x.w.c = b.u.a+b.u.b := congrArg Row.c xr
  have x4 : x.u.a+x.v.a+x.w.a = b.u.a := congrArg Row.a xc
  have x5 : x.u.b+x.v.b+x.w.b = b.u.b := congrArg Row.b xc
  have x6 : x.u.c+x.v.c+x.w.c = a.u.a+a.u.b := congrArg Row.c xc
  have y3 : y.w.a+y.w.b+y.w.c = a.v.c := congrArg Row.c yr
  have z3 : z.w.a+z.w.b+z.w.c = a.w.c := congrArg Row.c zr
  set X : Tab := ⟨x.u,x.v,⟨x.w.a,x.w.b,a.u.c+2*n-(x.w.a+x.w.b)⟩⟩ with hX
  have hXm : X ∈ tables (a.growTop (2*n)).u (b.growTop (2*n)).u := by
    rw [mem_tables]
    refine ⟨Row.ext x1 x2 ?_, Row.ext x4 x5 ?_⟩
    · change x.w.a+x.w.b+(a.u.c+2*n-(x.w.a+x.w.b)) = a.u.c+2*n
      omega
    · change x.u.c+x.v.c+(a.u.c+2*n-(x.w.a+x.w.b)) = b.u.c+2*n
      omega
  have mem := entry_mem_grid cga cgb hXm hy hz
  have num : (X+y+z).number = (x+y+z).number := rfl
  have cor : (X+y+z).cornerSize = (x+y+z).cornerSize := rfl
  have drop : X.dropLast = x.dropLast := rfl
  have small : y.w.c+z.w.c ≤ 1 := by omega
  have last : ((X+y+z).w.c : ℝ) = 2*n+e+(x+y+z).cornerSize := by
    have h := Tab.mem_grid.mp mem
    have k : ((X+y+z).w.c : ℤ) = 2*n+e+(x+y+z).cornerSize := by
      rw [← cor]
      unfold Tab.cornerSize
      omega
    exact_mod_cast k
  rw [mixN_last _ _ _ small, drop, ← hw _ mem, num, growCell, mixT_eq]
  by_cases h : y.w.c+z.w.c = 0
  · rw [if_pos h, if_pos h, mul_one]
    exact_mod_cast Packed.term_rep w (x+y+z).number (mixN x.dropLast y z : ℤ)
  · rw [if_neg h, if_neg h, Nat.cast_mul, last]
    have u := Packed.term_rep w (x+y+z).number 1
    have v := (u.zmul ((e+((x+y+z).cornerSize : ℕ)) * (mixN x.dropLast y z : ℤ))).add
      ((u.zmul (2*(mixN x.dropLast y z : ℤ))).shift hs)
    convert v using 1
    push_cast
    ring

end B26.Color
