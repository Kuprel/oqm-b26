import Slopes

/-!
# The closing identity

The two integer combinations, the comparison slacks and the nonnegative
modes add up to the estimate. This step uses only real arithmetic.
-/

namespace B26.Color.Coupled
open Finset

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

theorem arithmetic {F : ℝ} {h a b : ℕ → ℝ}
    (hF : 56/15 ≤ F)
    (h0 : h 0 = 1)
    (h5 : h 5 = 1)
    (h4 : h 4 = h 1)
    (h3 : h 3 = h 2)
    (a0 : a 0 = 1)
    (a5 : a 5 = 0)
    (a4 : a 4 = F - 1 + a 1 - a 2 + a 3)
    (b0 : b 0 = 1)
    (_ : b 5 = 0)
    (b1 : b 1 = 5 - a 1 - h 1)
    (b4 : b 4 = F - 1 + b 1 - b 2 + b 3)
    (a01 : 0 ≤ (1/6) * a 1 + (-1/12) * a 2 + (1/24) * a 3 + (-1/45) * a 4 + (5/396) * a 5)
    (a03 : 0 ≤ (1/120) * a 3 + (-1/90) * a 4 + (5/468) * a 5)
    (a14 : 0 ≤ (1/504) * a 0 + (-47/32760) * a 1 + (29/32760) * a 2 + (-11/32760) * a 3 + (-1/4680) * a 4 + (5/6552) * a 5)
    (h03 : 0 ≤ (1/816) * h 3 + (-1/1020) * h 4 + (5/8568) * h 5)
    (h14 : 0 ≤ (1/28) * h 0 + (-3/140) * h 1 + (1/140) * h 2 + (1/140) * h 3 + (-3/140) * h 4 + (1/28) * h 5)
    (b03 : 0 ≤ (1/969) * b 3 + (-16/20349) * b 4)
    (first : 0 ≤ (0x1b374633b22949e1ec3dd312d35dc5684b39cf26c4a2e81519189ef2ce3a287f5bc658a7874800000000) * (h 0) +
      (-0x11596a6bd6a206dc6e3edffeb08e28f2f5b6b9fc0cb76c04943b73aa192ce919f5ec1989049e00000000) * (F * h 0) +
      (0x589dd57f69b8ac3d85f1f1a606741cfe8246ce190e6655a7b5e40fdd94dd86b0cab1dfb93000000000) * (h 1) +
      (0x1bd87188e335acb41a8e3b8d68900d882cacc1c4e31c64aba91080ddf33eb03ece158dc6e5d00000000) * (F * h 1) +
      (-0xc7b11ac0ffbc55240e9fdc238a7bc49242e725120db6f90cf3dd60f0ab1576ff78e730529f800000000) * (a 1) +
      (-0x32d5fd279b49a5dd6cd6dac43e416e92d64eac7ea5ea622ae331bd2950bda507cd4a7a9a56500000000) * (F * a 1) +
      (0x1b7fd5982c41a94be5dac3ae6452df33e95db1ae18399eb8cd4a55ac8f89bf56d8a25a9169000000000) * (h 2) +
      (-0x1b0ba5c68a2df99802619d41297be7f73717a4cafacebc64a1432150733c2b5d2bb11d70f9c00000000) * (F * h 2) +
      (0xfa54b767cec067b076422af3f311722b37c9d007d6781a18e80cbf76919556031e51a2b92d800000000) * (a 2) +
      (0x96439eeab7567f0abf606b671fd9a3d573f8f3412c1a06db2fe362a49caa6b91442e177b3600000000) * (F * a 2) +
      (-0x136c75830c6006a408006b958b619c32c66561c9937fad7eb506bdf94dfa926377a6c01c5e280000000) * (F * b 2) +
      (-0xbabaf86dc8a2f39060996993cc07183d7739cef91bc7e46e322556d6ca4ad50618c75ccfcf400000000) * (a 3) +
      (-0x1bebf8f681c11d523cf9dbe0cc2585af5cf59acb7944f00a3a55a2fd481c30c4dccb44d732e00000000) * (F * a 3) +
      (0x1284e7a8225b212f9f44329a6fae782c47ed09e806f02dc2234818ac3bfd228713324f5fa2580000000) * (F * b 3) +
      (0xbf08b9e716705839e8c0a65481c15785fb0564d92ac6113ec8992c98ef0876cfd6d6d7cd88800000000) * (a 4) +
      (0x2ebef29363d035a3a1af4bcb41ea7a974d1d4b1b998da114c017fe41b3c6ffd0940353cb38600000000) * (F * a 4))
    (second : 0 ≤ (0x416dedbe9d970c101ef48168a67846ce7c0d0080cc3f9d296754d61d231917320d7a9abdf3000000000) * (h 0) +
      (-0x471f80ba6f868041bc8757e29da8c7fafcf838607efed6220fa616ca8bed404cac76389dd0e00000000) * (F * h 0) +
      (-0x4f392bbfae77bd5566f53e1e10697c1a5acc7984eea499bb00224f15f1726da837ed8431a000000000) * (h 1) +
      (0x1d1a701a9218624e2b7edbf31b15cf70da62a7c37354908e29664ea9445fb0ce998cfc014c300000000) * (F * h 1) +
      (0x2da0d637b1982abf499882a3a2ec80121f4cf744ecd53edfdd9b4ecefd04ddd99084cc3026000000000) * (b 1) +
      (-0x13b03411f3e47aa619377055d207c07bb4a3a2accd922c3ce4c446edfffbdf373061c73468100000000) * (F * b 1) +
      (0x10adca8a84e8b629f65a2bfda1da932a587a8dd053d502787b9c9afc367063a07a2f8ad84c800000000) * (h 2) +
      (-0xe4b5ae54d68852b66dfafbba39e9fc2ba72ff264b39316096eb3f75c290ee38a965c028f3c00000000) * (F * h 2) +
      (0xdd36f78c30270adbd8dc906d763e32e286db801c24efbea095585ddabad081d6b4760eccc000000000) * (b 2) +
      (0x7b2e27172e15b930cf9880ed7b0551261e653bf895a4e9be70d8426dadc086ae0d66c761d680000000) * (F * b 2) +
      (-0x388694e274b6cc238446734432f940f928725c9880ba917ff5fce80b79bf4545154bbca59a00000000) * (F * a 2) +
      (0x64ef04147a6bffc776da89c72a11d846e131a65369538e413a32136dd7c7283a8ab2179909000000000) * (b 3) +
      (-0x35756ac70f68070461e814f401b6d4b35013d1cc4e400cc592f845731dd6831a7d24a384fb780000000) * (F * b 3) +
      (0x506f9c0bbf3d0bfc37b089292e2708fa0169ecf45b20ee6ccd93f4d7bf9898a0aaa5eb90d980000000) * (F * a 3) +
      (0x17d434b1d934cf85addcbf6d50ab6652fa79336e9570e8a80bac69ae90aa8a415162755665400000000) * (F * b 4)) :
    ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧
      u * ((75/56) * slope 5 h - a 4) + v * ((75/56) * (slope 5 b - (11/4) * F) - (1/4) * a 4) ≤ 56/15 - F := by
  have hF := sub_nonneg.mpr hF
  replace a01 := mul_nonneg (show (0:ℝ) ≤ 0x2204f149c79cb03a593cd731393bc942c69e1fcd9c057399d72d897ddd9e3b420ea913f89e3000000000 by norm_num) (mul_nonneg hF a01)
  replace a03 := mul_nonneg (show (0:ℝ) ≤ 0x3b671f590f3f568da21697fdb938d7ac2b6d75fbe0862556e660ee5414788adba06bf2fc53ac00000000 by norm_num) (mul_nonneg hF a03)
  replace a14 := mul_nonneg (show (0:ℝ) ≤ 0xe20af3bbb79a5a8163e1cd6cba085bb434653e3df5d2915eaedf72ce72fb65dd6422831fbabe000000000 by norm_num) (mul_nonneg hF a14)
  replace h03 := mul_nonneg (show (0:ℝ) ≤ 0x33a9bb792243363c182178e57b0402c3110da8618a9c2558fbedca8156dcd7486eb97a7e328f000000000 by norm_num) (mul_nonneg hF h03)
  replace h14 := mul_nonneg (show (0:ℝ) ≤ 0x6df3aba8eb76cad0fd9100d8496caea3a592b53229784ac9b83e3fded24646911e7cacac109200000000 by norm_num) (mul_nonneg hF h14)
  replace b03 := mul_nonneg (show (0:ℝ) ≤ 0xb0a1cdfdad4647759aeb66fde7ebac74ba3fb6c31254c74c7f66355a629e66cbeee0cd21a970e00000000 by norm_num) (mul_nonneg hF b03)
  have all := add_nonneg first second
  replace all := add_nonneg all a01
  replace all := add_nonneg all a03
  replace all := add_nonneg all a14
  replace all := add_nonneg all h03
  replace all := add_nonneg all h14
  replace all := add_nonneg all b03
  refine ⟨0x52402ff6b925364cb30ba8c599a822725a4d176da1a2f540e76d14aabb618e60eb6d504b44000000000/0x770e42077c7c066d91bb67160a31e7d07fa2232b63bcd609e2d32ee2757ad622094ee499000000000, 0x2c64784d23dd40d9f0dbbd9e0294c4fccbbe975a52fc54db052eb346e45bdee83379bb48d0000000000/0x770e42077c7c066d91bb67160a31e7d07fa2232b63bcd609e2d32ee2757ad622094ee499000000000, by norm_num, by norm_num, ?_⟩
  have t : (0:ℝ) < 0x770e42077c7c066d91bb67160a31e7d07fa2232b63bcd609e2d32ee2757ad622094ee499000000000 := by norm_num
  refine le_of_mul_le_mul_left ?_ t
  refine sub_nonneg.mp (all.trans_eq ?_)
  norm_num only [slope, sum_range_succ, range_zero, sum_empty, h0, h5, h4, h3, a0, a5, a4, b0, b4, b1]
  ring

end B26.Color.Coupled
