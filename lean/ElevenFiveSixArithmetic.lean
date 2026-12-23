import Slopes

/-!
# The closing identity

The two integer combinations, the comparison slacks and the nonnegative
modes add up to the estimate. This step uses only real arithmetic.
-/

namespace B26.Color.ElevenFiveSix
open Finset

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

theorem arithmetic {F : ℝ} {h a b : ℕ → ℝ}
    (hF : 14/3 ≤ F)
    (h0 : h 0 = 1)
    (h5 : h 5 = 1)
    (h4 : h 4 = h 1)
    (h3 : h 3 = h 2)
    (a0 : a 0 = 1)
    (a5 : a 5 = 0)
    (a4 : a 4 = F - 1 + a 1 - a 2 + a 3)
    (b0 : b 0 = 1)
    (b5 : b 5 = 0)
    (b1 : b 1 = 5 - a 1 - h 1)
    (b4 : b 4 = F - 1 + b 1 - b 2 + b 3)
    (a01 : 0 ≤ (1/8) * a 1 + (-1/20) * a 2 + (9/440) * a 3 + (-1/110) * a 4 + (5/1144) * a 5)
    (a14 : 0 ≤ (5/1456) * a 0 + (-3/1232) * a 1 + (23/16016) * a 2 + (-1/2288) * a 3 + (-9/16016) * a 4 + (25/16016) * a 5)
    (h02 : 0 ≤ (1/120) * h 2 + (-1/240) * h 3 + (1/570) * h 4 + (-1/1368) * h 5)
    (b03 : 0 ≤ (1/680) * b 3 + (-2/1615) * b 4 + (1/1292) * b 5)
    (b04 : 0 ≤ (1/3876) * b 4 + (-25/81396) * b 5)
    (b13 : 0 ≤ (2/21) * b 0 + (-2/63) * b 1 + (-1/315) * b 2 + (1/105) * b 3 + (4/315) * b 4 + (-4/63) * b 5)
    (third : 0 ≤ (9/14) * slope 5 h - b 4)
    (first : 0 ≤ (0x288a0e00e590ff4cfac8b029241d9e6bb7939d707e5e53373c000000000000000000000000) * (h 0) +
      (-0x1b8dc2e1a12f7d895da3154739fcb11cd209cf68fe55b80fdf000000000000000000000000) * (F * h 0) +
      (-0x30824a8f1786fdea3e959ad737b4e3f28b27c1af662b5b000000000000000000000000000) * (h 1) +
      (0x3b92bc4e799d0e6a7e128fbc8be4522010fafb595fc999000000000000000000000000000) * (F * h 1) +
      (-0x23f2450b11ed1c19b1de7520d4a23a97436e937bd865a1f280000000000000000000000000) * (a 1) +
      (-0xf9782aeced25358430bec6e939fe83507df491be901ad371000000000000000000000000) * (F * a 1) +
      (0x6658af5609973512b08c5bf838c0efcd4dcff778dc95e6600000000000000000000000000) * (h 2) +
      (-0x35549356cd526e4af3fbf0955867466e465228685657a8d00000000000000000000000000) * (F * h 2) +
      (0x23ab4b5549eb5043004ebf9cfdd05c8e2b8d8d87d9d73f6620000000000000000000000000) * (a 2) +
      (-0x1a7775239df395e6d65bfc286a8a01d3b2cc24205674326df000000000000000000000000) * (F * a 2) +
      (-0x1d4fcad4e4f57863e82a9be4db60c74b97ae4b2bc0d629640000000000000000000000000) * (F * b 2) +
      (-0x1a904db6461c0a0d049099edccdb84a2d8eb5ec1a0fcd0d7c0000000000000000000000000) * (a 3) +
      (-0x63ba042b89e56148eeef2cd209b0b49871538c601baf3c0b000000000000000000000000) * (F * a 3) +
      (0x17448d6a95ff702e65580f90750d989d9512def1d98e96540000000000000000000000000) * (F * b 3) +
      (0x1942bb5849b121036cac9e58073a434be7e9ed4abf1aabd694000000000000000000000000) * (a 4) +
      (0x2dd5dcd99b143d238b45f1ebb77bf954fc9c8d4506f0058ef000000000000000000000000) * (F * a 4))
    (second : 0 ≤ (0x8c4f76ec2fca85f3657b07d4d929d127fec094381efa9bbb8800000000000000000000000) * (h 0) +
      (0x10da3ddd83227fea8c7c991e5568e634c79d795b81440230d9800000000000000000000000) * (F * h 0) +
      (-0xb67824ea77a5bf9f3f52ada0b1bf2fc65ea0d63be1f88a00000000000000000000000000) * (h 1) +
      (0x17ac0bfadd6df766abc62be05f2e7c58fed7ebb95560bb045000000000000000000000000) * (F * h 1) +
      (0x22b06bcdfadc458dc8d16404cce51db01f212cf598060e00f9800000000000000000000000) * (b 1) +
      (-0x185f98dd32e1e5eb289b7ed51cbc9b99cd6132e0bc8568712000000000000000000000000) * (F * b 1) +
      (0x161645f9bf384ab3423f6633b57686856023e0f7f1dd39400000000000000000000000000) * (h 2) +
      (-0xbe2fbb375e2eb4b4eb5bcd047cdaa911a3f2e34b563d8add000000000000000000000000) * (F * h 2) +
      (-0x1f506d129b481e526bc36e4bf5eb7c2212bb8bfc3f61617361800000000000000000000000) * (b 2) +
      (0x13212609e72affcd902307f0eab77e31a7c7fd928818673c2000000000000000000000000) * (F * b 2) +
      (-0x23e10c6db5623f1c9a6fe9e1e528336a4993c5aa44b9b612000000000000000000000000) * (F * a 2) +
      (0x1f89d9bf6726cac8606608d085a7aeb47a2f2bb7f20d5147a8800000000000000000000000) * (b 3) +
      (-0x241f32d2cdc6c93e564f8855f8b9cd3001a863948c94d7ca1800000000000000000000000) * (F * b 3) +
      (0x3b92e5524d843c6621cda166f54ac087a0566995e2021f0c000000000000000000000000) * (F * a 3) +
      (-0x231db201d855256b2582285f4f54d6a4ca07a36ca7ee7804dc000000000000000000000000) * (b 4) +
      (0x2f6317535afca474727296c69a1744a5538fa90fce5c25e98400000000000000000000000) * (F * b 4)) :
    ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧
      u * ((5/4) * slope 5 h - a 4) + v * (1 * (slope 5 b - (56/25) * F) - (9/25) * a 4) ≤ 14/3 - F := by
  have hF := sub_nonneg.mpr hF
  replace a01 := mul_nonneg (show (0:ℝ) ≤ 0x299e5b94ac3665781491c7a7cd8050e15e20e503a51d5d2e00000000000000000000000000 by norm_num) (mul_nonneg hF a01)
  replace a14 := mul_nonneg (show (0:ℝ) ≤ 0xc6ffc2309aff519facf2a041a160d0f82c98aa62f3cb07948b0000000000000000000000000 by norm_num) (mul_nonneg hF a14)
  replace h02 := mul_nonneg (show (0:ℝ) ≤ 0x126722f74693dc21c78a840c5ce64c5ae866923bcdc14a3a000000000000000000000000000 by norm_num) (mul_nonneg hF h02)
  replace b03 := mul_nonneg (show (0:ℝ) ≤ 0x380647c874fd6ec8a970bce1dc681fa5933615657cc958851cc000000000000000000000000 by norm_num) (mul_nonneg hF b03)
  replace b04 := mul_nonneg (show (0:ℝ) ≤ 0x18d5942c318e9d404f6bddaf132d32c07b19029234a82db76ddf000000000000000000000000 by norm_num) (mul_nonneg hF b04)
  replace b13 := mul_nonneg (show (0:ℝ) ≤ 0x1324a49f56b745a810473493242026e0418b6105bf1486dae2000000000000000000000000 by norm_num) (mul_nonneg hF b13)
  replace third := mul_nonneg (show (0:ℝ) ≤ 0x46e9df4643159776e78f43b164c1440b45e83ec25e08e22e6000000000000000000000000 by norm_num) (mul_nonneg hF third)
  have all := add_nonneg first second
  replace all := add_nonneg all a01
  replace all := add_nonneg all a14
  replace all := add_nonneg all h02
  replace all := add_nonneg all b03
  replace all := add_nonneg all b04
  replace all := add_nonneg all b13
  replace all := add_nonneg all third
  refine ⟨0x8fee1e9127101b707b05637a645502eebb396301203dca228000000000000000000000000/0x1b580159af8ecc71c431a41e9400a7a707bf62d5f5ed7449000000000000000000000000, 0x67e9e4cce6bdb5a8b5273dc323212153385d2eb1cc29139cc000000000000000000000000/0x1b580159af8ecc71c431a41e9400a7a707bf62d5f5ed7449000000000000000000000000, by norm_num, by norm_num, ?_⟩
  have t : (0:ℝ) < 0x1b580159af8ecc71c431a41e9400a7a707bf62d5f5ed7449000000000000000000000000 := by norm_num
  refine le_of_mul_le_mul_left ?_ t
  refine sub_nonneg.mp (all.trans_eq ?_)
  norm_num only [slope, sum_range_succ, range_zero, sum_empty, h0, h5, h4, h3, a0, a5, a4, b0, b5, b4, b1]
  ring

end B26.Color.ElevenFiveSix
