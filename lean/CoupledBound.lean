import CoupledXSum
import CoupledZSum
import PairRelations
import CoupledThird
import CoupledModes
import CoupledArithmetic

/-!
# The coupled estimate for 13, 5 and 4 particles
-/

namespace B26.Color.Coupled
open Finset B26.Fock Ladder

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

theorem mirror : ∀ k < 5+1, same CoupledZ.classes (readSelf k) (readSelf (5-k)) = true := by
  decide +kernel
theorem full : same CoupledZ.classes (readCorner 5 5) (fun _ => 0) = true := by decide +kernel
theorem fullMixed : same CoupledZ.classes (readMixedMerged 5) (fun _ => 0) = true := by decide +kernel
theorem count : same CoupledZ.classes
    (fun t => readSelfMerged 1 t + readCorner 5 1 t + readMixedMerged 1 t)
    (fun t => ((5:ℕ):ℤ) * readSelfMerged 0 t) = true := by decide +kernel

noncomputable section

lemma first_expand (P : Poly Three) : ∑ t ∈ (grid 5 5 9).toFinset, (CoupledX.weight t : ℝ) * realCoeff P t =
      (0x1b374633b22949e1ec3dd312d35dc5684b39cf26c4a2e81519189ef2ce3a287f5bc658a7874800000000) * pairing 5 9 P (readSelf 0) +
      (-0x11596a6bd6a206dc6e3edffeb08e28f2f5b6b9fc0cb76c04943b73aa192ce919f5ec1989049e00000000) * pairing 5 9 P (holeSelfMerged 0) +
      (0x589dd57f69b8ac3d85f1f1a606741cfe8246ce190e6655a7b5e40fdd94dd86b0cab1dfb93000000000) * pairing 5 9 P (readSelf 1) +
      (0x1bd87188e335acb41a8e3b8d68900d882cacc1c4e31c64aba91080ddf33eb03ece158dc6e5d00000000) * pairing 5 9 P (holeSelfMerged 1) +
      (-0xc7b11ac0ffbc55240e9fdc238a7bc49242e725120db6f90cf3dd60f0ab1576ff78e730529f800000000) * pairing 5 9 P (holeMixed 5 1) +
      (-0x32d5fd279b49a5dd6cd6dac43e416e92d64eac7ea5ea622ae331bd2950bda507cd4a7a9a56500000000) * pairing 5 9 P (holeMixedMerged 5 1) +
      (0x1b7fd5982c41a94be5dac3ae6452df33e95db1ae18399eb8cd4a55ac8f89bf56d8a25a9169000000000) * pairing 5 9 P (readSelf 2) +
      (-0x1b0ba5c68a2df99802619d41297be7f73717a4cafacebc64a1432150733c2b5d2bb11d70f9c00000000) * pairing 5 9 P (holeSelfMerged 2) +
      (0xfa54b767cec067b076422af3f311722b37c9d007d6781a18e80cbf76919556031e51a2b92d800000000) * pairing 5 9 P (holeMixed 5 2) +
      (0x96439eeab7567f0abf606b671fd9a3d573f8f3412c1a06db2fe362a49caa6b91442e177b3600000000) * pairing 5 9 P (holeMixedMerged 5 2) +
      (-0x136c75830c6006a408006b958b619c32c66561c9937fad7eb506bdf94dfa926377a6c01c5e280000000) * pairing 5 9 P (holeCorner 2) +
      (-0xbabaf86dc8a2f39060996993cc07183d7739cef91bc7e46e322556d6ca4ad50618c75ccfcf400000000) * pairing 5 9 P (holeMixed 5 3) +
      (-0x1bebf8f681c11d523cf9dbe0cc2585af5cf59acb7944f00a3a55a2fd481c30c4dccb44d732e00000000) * pairing 5 9 P (holeMixedMerged 5 3) +
      (0x1284e7a8225b212f9f44329a6fae782c47ed09e806f02dc2234818ac3bfd228713324f5fa2580000000) * pairing 5 9 P (holeCorner 3) +
      (0xbf08b9e716705839e8c0a65481c15785fb0564d92ac6113ec8992c98ef0876cfd6d6d7cd88800000000) * pairing 5 9 P (holeMixed 5 4) +
      (0x2ebef29363d035a3a1af4bcb41ea7a974d1d4b1b998da114c017fe41b3c6ffd0940353cb38600000000) * pairing 5 9 P (holeMixedMerged 5 4) := by
  simp only [pairing, CoupledX.weight, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_ofNat, add_mul, mul_assoc,
    sum_add_distrib, mul_sum]

lemma second_expand (P : Poly Three) : ∑ t ∈ (grid 5 5 4).toFinset, (CoupledZ.weight t : ℝ) * realCoeff P t =
      (0x416dedbe9d970c101ef48168a67846ce7c0d0080cc3f9d296754d61d231917320d7a9abdf3000000000) * pairing 5 4 P (readSelf 0) +
      (-0x471f80ba6f868041bc8757e29da8c7fafcf838607efed6220fa616ca8bed404cac76389dd0e00000000) * pairing 5 4 P (readSelfMerged 0) +
      (-0x4f392bbfae77bd5566f53e1e10697c1a5acc7984eea499bb00224f15f1726da837ed8431a000000000) * pairing 5 4 P (readSelf 1) +
      (0x1d1a701a9218624e2b7edbf31b15cf70da62a7c37354908e29664ea9445fb0ce998cfc014c300000000) * pairing 5 4 P (readSelfMerged 1) +
      (0x2da0d637b1982abf499882a3a2ec80121f4cf744ecd53edfdd9b4ecefd04ddd99084cc3026000000000) * pairing 5 4 P (readMixed 1) +
      (-0x13b03411f3e47aa619377055d207c07bb4a3a2accd922c3ce4c446edfffbdf373061c73468100000000) * pairing 5 4 P (readMixedMerged 1) +
      (0x10adca8a84e8b629f65a2bfda1da932a587a8dd053d502787b9c9afc367063a07a2f8ad84c800000000) * pairing 5 4 P (readSelf 2) +
      (-0xe4b5ae54d68852b66dfafbba39e9fc2ba72ff264b39316096eb3f75c290ee38a965c028f3c00000000) * pairing 5 4 P (readSelfMerged 2) +
      (0xdd36f78c30270adbd8dc906d763e32e286db801c24efbea095585ddabad081d6b4760eccc000000000) * pairing 5 4 P (readMixed 2) +
      (0x7b2e27172e15b930cf9880ed7b0551261e653bf895a4e9be70d8426dadc086ae0d66c761d680000000) * pairing 5 4 P (readMixedMerged 2) +
      (-0x388694e274b6cc238446734432f940f928725c9880ba917ff5fce80b79bf4545154bbca59a00000000) * pairing 5 4 P (readCorner 5 2) +
      (0x64ef04147a6bffc776da89c72a11d846e131a65369538e413a32136dd7c7283a8ab2179909000000000) * pairing 5 4 P (readMixed 3) +
      (-0x35756ac70f68070461e814f401b6d4b35013d1cc4e400cc592f845731dd6831a7d24a384fb780000000) * pairing 5 4 P (readMixedMerged 3) +
      (0x506f9c0bbf3d0bfc37b089292e2708fa0169ecf45b20ee6ccd93f4d7bf9898a0aaa5eb90d980000000) * pairing 5 4 P (readCorner 5 3) +
      (0x17d434b1d934cf85addcbf6d50ab6652fa79336e9570e8a80bac69ae90aa8a415162755665400000000) * pairing 5 4 P (readMixedMerged 4) := by
  simp only [pairing, CoupledZ.weight, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_ofNat, add_mul, mul_assoc,
    sum_add_distrib, mul_sum]

lemma factors : factor 5 13 4 = 56/15 ∧ factor 9 4 9 = 5 ∧ factor 5 9 8 = 5 := by
  norm_num [factor, yang, fac, Nat.factorial]

variable {ι : Type} [LinearOrder ι] [Fintype ι]

theorem estimate (hd : Fintype.card ι = 22) : Coupled.Estimate ι 13 4 4 (1/2) := by
  intro x y h hF
  obtain ⟨f1,f2,f3⟩ := factors
  change Maximizes 5 13 y x at h
  change factor 5 13 4 ≤ _ at hF
  rw [f1] at hF
  have pos : 0 < Fock.sq (wedge y x) := lt_of_lt_of_le (by norm_num) hF
  obtain ⟨g,-⟩ := companion (r := 4) h (by omega) pos
  have r0 {k : ℕ} (hk : k < 5+1) := first_readings (r := 4) (by decide) h (by omega) pos (by norm_num) hk
  have r1 {k : ℕ} (hk : k < 5+1) := second_readings (r := 4) h (by omega) pos hk
  have first := CoupledX.weight_nonneg (orbit_shape (r := 8) h.dx
    (holes_degree (q := 9) (by omega) h.dy) h.nx ((holes_sq x).trans h.ny) (by omega))
  have second := CoupledZ.weight_nonneg (orbit_shape (r := 13) g.dx g.dy g.nx g.ny (by omega))
  rw [first_expand, ← (r0 (k := 0) (by norm_num)).1, ← (r0 (k := 0) (by norm_num)).2.1,
    ← (r0 (k := 1) (by norm_num)).1, ← (r0 (k := 1) (by norm_num)).2.1,
    ← (r0 (k := 1) (by norm_num)).2.2.1, ← (r0 (k := 1) (by norm_num)).2.2.2.1,
    ← (r0 (k := 2) (by norm_num)).1, ← (r0 (k := 2) (by norm_num)).2.1,
    ← (r0 (k := 2) (by norm_num)).2.2.1, ← (r0 (k := 2) (by norm_num)).2.2.2.1,
    ← (r0 (k := 2) (by norm_num)).2.2.2.2, ← (r0 (k := 3) (by norm_num)).2.2.1,
    ← (r0 (k := 3) (by norm_num)).2.2.2.1, ← (r0 (k := 3) (by norm_num)).2.2.2.2,
    ← (r0 (k := 4) (by norm_num)).2.2.1, ← (r0 (k := 4) (by norm_num)).2.2.2.1] at first
  rw [second_expand, ← (r1 (k := 0) (by norm_num)).1, ← (r1 (k := 0) (by norm_num)).2.1,
    ← (r1 (k := 1) (by norm_num)).1, ← (r1 (k := 1) (by norm_num)).2.1,
    ← (r1 (k := 1) (by norm_num)).2.2.1, ← (r1 (k := 1) (by norm_num)).2.2.2.1,
    ← (r1 (k := 2) (by norm_num)).1, ← (r1 (k := 2) (by norm_num)).2.1,
    ← (r1 (k := 2) (by norm_num)).2.2.1, ← (r1 (k := 2) (by norm_num)).2.2.2.1,
    ← (r1 (k := 2) (by norm_num)).2.2.2.2, ← (r1 (k := 3) (by norm_num)).2.2.1,
    ← (r1 (k := 3) (by norm_num)).2.2.2.1, ← (r1 (k := 3) (by norm_num)).2.2.2.2,
    ← (r1 (k := 4) (by norm_num)).2.2.2.1] at second
  obtain ⟨⟨h0,hs⟩,⟨a0,az,wa⟩,b0,bz,wb,b1⟩ := overlap_relations CoupledZ.classesValid (by decide) h (by omega) pos
    mirror full fullMixed count
  have a0 : traceMoment 5 0 y x = 1 := a0
  have az : traceMoment 5 5 y x = 0 := az
  have b0 : traceMoment 5 0 y (third x y) = 1 := b0
  have bz : traceMoment 5 5 y (third x y) = 0 := bz
  have wa' : traceMoment 5 4 y x = Fock.sq (wedge y x) - 1 + traceMoment 5 1 y x - traceMoment 5 2 y x + traceMoment 5 3 y x := by
    simp only [sum_range_succ, range_zero, sum_empty] at wa
    linear_combination -wa - a0 + az
  have wb' : traceMoment 5 4 y (third x y) = Fock.sq (wedge y x) - 1 + traceMoment 5 1 y (third x y) - traceMoment 5 2 y (third x y) + traceMoment 5 3 y (third x y) := by
    simp only [sum_range_succ, range_zero, sum_empty] at wb
    linear_combination -wb - b0 + bz
  obtain ⟨e1,e2⟩ := slack_overlaps (k := 4) (r := 4) h (by omega) pos (1/2)
  have sym (k : ℕ) (hk : k ≤ 4) : traceMoment 4 k (third x y) y =
      traceMoment 5 k y (third x y) := trace_symm g.dy h.dx hk (by omega)
  have a01 := mode_a01 h.dx h.dy hd
  have a03 := mode_a03 h.dx h.dy hd
  have a14 := mode_a14 h.dx h.dy hd
  have h03 := mode_h03 h.dx hd
  have h14 := mode_h14 h.dx hd
  have b03 := mode_b03 h.dx g.dy hd
  rw [sym 3 (by norm_num), sym 4 (by norm_num)] at b03
  obtain ⟨u,v,hu,hv,k⟩ := arithmetic (F := Fock.sq (wedge y x))
    (h := fun k => traceMoment 5 k y y) (a := fun k => traceMoment 5 k y x)
    (b := fun k => traceMoment 5 k y (third x y)) hF h0
    ((hs 5 (by norm_num)).trans h0) (hs 4 (by norm_num)) (hs 3 (by norm_num))
    a0 az wa' b0 bz (by exact_mod_cast b1) wb' a01 a03 a14 h03 h14 b03 first second
  refine ⟨u,v,hu,hv,?_⟩
  rw [e1, e2]
  change _ ≤ factor 5 13 4 - _
  rw [f1]
  refine (le_of_eq ?_).trans k
  norm_num [f1, f2, f3]
  try ring

end
end B26.Color.Coupled
