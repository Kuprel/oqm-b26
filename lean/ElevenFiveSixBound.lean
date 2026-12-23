import ElevenFiveSixXSum
import ElevenFiveSixZSum
import PairRelations
import CoupledThird
import ElevenFiveSixModes
import ElevenFiveSixArithmetic

/-!
# The coupled estimate for 11, 5 and 6 particles
-/

namespace B26.Color.ElevenFiveSix
open Finset B26.Fock Ladder

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

theorem mirror : ∀ k < 5+1, same ElevenFiveSixZ.classes (readSelf k) (readSelf (5-k)) = true := by
  decide +kernel
theorem full : same ElevenFiveSixZ.classes (readCorner 5 5) (fun _ => 0) = true := by decide +kernel
theorem fullMixed : same ElevenFiveSixZ.classes (readMixedMerged 5) (fun _ => 0) = true := by decide +kernel
theorem count : same ElevenFiveSixZ.classes
    (fun t => readSelfMerged 1 t + readCorner 5 1 t + readMixedMerged 1 t)
    (fun t => ((5:ℕ):ℤ) * readSelfMerged 0 t) = true := by decide +kernel

noncomputable section

lemma first_expand (P : Poly Three) : ∑ t ∈ (grid 5 5 11).toFinset, (ElevenFiveSixX.weight t : ℝ) * realCoeff P t =
      (0x288a0e00e590ff4cfac8b029241d9e6bb7939d707e5e53373c000000000000000000000000) * pairing 5 11 P (readSelf 0) +
      (-0x1b8dc2e1a12f7d895da3154739fcb11cd209cf68fe55b80fdf000000000000000000000000) * pairing 5 11 P (holeSelfMerged 0) +
      (-0x30824a8f1786fdea3e959ad737b4e3f28b27c1af662b5b000000000000000000000000000) * pairing 5 11 P (readSelf 1) +
      (0x3b92bc4e799d0e6a7e128fbc8be4522010fafb595fc999000000000000000000000000000) * pairing 5 11 P (holeSelfMerged 1) +
      (-0x23f2450b11ed1c19b1de7520d4a23a97436e937bd865a1f280000000000000000000000000) * pairing 5 11 P (holeMixed 5 1) +
      (-0xf9782aeced25358430bec6e939fe83507df491be901ad371000000000000000000000000) * pairing 5 11 P (holeMixedMerged 5 1) +
      (0x6658af5609973512b08c5bf838c0efcd4dcff778dc95e6600000000000000000000000000) * pairing 5 11 P (readSelf 2) +
      (-0x35549356cd526e4af3fbf0955867466e465228685657a8d00000000000000000000000000) * pairing 5 11 P (holeSelfMerged 2) +
      (0x23ab4b5549eb5043004ebf9cfdd05c8e2b8d8d87d9d73f6620000000000000000000000000) * pairing 5 11 P (holeMixed 5 2) +
      (-0x1a7775239df395e6d65bfc286a8a01d3b2cc24205674326df000000000000000000000000) * pairing 5 11 P (holeMixedMerged 5 2) +
      (-0x1d4fcad4e4f57863e82a9be4db60c74b97ae4b2bc0d629640000000000000000000000000) * pairing 5 11 P (holeCorner 2) +
      (-0x1a904db6461c0a0d049099edccdb84a2d8eb5ec1a0fcd0d7c0000000000000000000000000) * pairing 5 11 P (holeMixed 5 3) +
      (-0x63ba042b89e56148eeef2cd209b0b49871538c601baf3c0b000000000000000000000000) * pairing 5 11 P (holeMixedMerged 5 3) +
      (0x17448d6a95ff702e65580f90750d989d9512def1d98e96540000000000000000000000000) * pairing 5 11 P (holeCorner 3) +
      (0x1942bb5849b121036cac9e58073a434be7e9ed4abf1aabd694000000000000000000000000) * pairing 5 11 P (holeMixed 5 4) +
      (0x2dd5dcd99b143d238b45f1ebb77bf954fc9c8d4506f0058ef000000000000000000000000) * pairing 5 11 P (holeMixedMerged 5 4) := by
  simp only [pairing, ElevenFiveSixX.weight, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_ofNat, add_mul, mul_assoc,
    sum_add_distrib, mul_sum]

lemma second_expand (P : Poly Three) : ∑ t ∈ (grid 5 5 6).toFinset, (ElevenFiveSixZ.weight t : ℝ) * realCoeff P t =
      (0x8c4f76ec2fca85f3657b07d4d929d127fec094381efa9bbb8800000000000000000000000) * pairing 5 6 P (readSelf 0) +
      (0x10da3ddd83227fea8c7c991e5568e634c79d795b81440230d9800000000000000000000000) * pairing 5 6 P (readSelfMerged 0) +
      (-0xb67824ea77a5bf9f3f52ada0b1bf2fc65ea0d63be1f88a00000000000000000000000000) * pairing 5 6 P (readSelf 1) +
      (0x17ac0bfadd6df766abc62be05f2e7c58fed7ebb95560bb045000000000000000000000000) * pairing 5 6 P (readSelfMerged 1) +
      (0x22b06bcdfadc458dc8d16404cce51db01f212cf598060e00f9800000000000000000000000) * pairing 5 6 P (readMixed 1) +
      (-0x185f98dd32e1e5eb289b7ed51cbc9b99cd6132e0bc8568712000000000000000000000000) * pairing 5 6 P (readMixedMerged 1) +
      (0x161645f9bf384ab3423f6633b57686856023e0f7f1dd39400000000000000000000000000) * pairing 5 6 P (readSelf 2) +
      (-0xbe2fbb375e2eb4b4eb5bcd047cdaa911a3f2e34b563d8add000000000000000000000000) * pairing 5 6 P (readSelfMerged 2) +
      (-0x1f506d129b481e526bc36e4bf5eb7c2212bb8bfc3f61617361800000000000000000000000) * pairing 5 6 P (readMixed 2) +
      (0x13212609e72affcd902307f0eab77e31a7c7fd928818673c2000000000000000000000000) * pairing 5 6 P (readMixedMerged 2) +
      (-0x23e10c6db5623f1c9a6fe9e1e528336a4993c5aa44b9b612000000000000000000000000) * pairing 5 6 P (readCorner 5 2) +
      (0x1f89d9bf6726cac8606608d085a7aeb47a2f2bb7f20d5147a8800000000000000000000000) * pairing 5 6 P (readMixed 3) +
      (-0x241f32d2cdc6c93e564f8855f8b9cd3001a863948c94d7ca1800000000000000000000000) * pairing 5 6 P (readMixedMerged 3) +
      (0x3b92e5524d843c6621cda166f54ac087a0566995e2021f0c000000000000000000000000) * pairing 5 6 P (readCorner 5 3) +
      (-0x231db201d855256b2582285f4f54d6a4ca07a36ca7ee7804dc000000000000000000000000) * pairing 5 6 P (readMixed 4) +
      (0x2f6317535afca474727296c69a1744a5538fa90fce5c25e98400000000000000000000000) * pairing 5 6 P (readMixedMerged 4) := by
  simp only [pairing, ElevenFiveSixZ.weight, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_ofNat, add_mul, mul_assoc,
    sum_add_distrib, mul_sum]

lemma factors : factor 5 11 6 = 14/3 ∧ factor 7 6 9 = 35/6 ∧ factor 5 7 10 = 14/3 ∧ factor 2 11 9 = 3 := by
  norm_num [factor, yang, fac, Nat.factorial]

variable {ι : Type} [LinearOrder ι] [Fintype ι]

theorem estimate (hd : Fintype.card ι = 22) : Coupled.ThirdEstimate ι 11 4 6 (2/5) := by
  intro x y h ht hF
  obtain ⟨f1,f2,f3,f4⟩ := factors
  change Maximizes 5 11 y x at h
  change factor 5 11 6 ≤ _ at hF
  rw [f1] at hF
  have pos : 0 < Fock.sq (wedge y x) := lt_of_lt_of_le (by norm_num) hF
  obtain ⟨g,-⟩ := companion (r := 6) h (by omega) pos
  have r0 {k : ℕ} (hk : k < 5+1) := first_readings (r := 6) (by decide) h (by omega) pos (by norm_num) hk
  have r1 {k : ℕ} (hk : k < 5+1) := second_readings (r := 6) h (by omega) pos hk
  have first := ElevenFiveSixX.weight_nonneg (orbit_shape (r := 6) h.dx
    (holes_degree (q := 11) (by omega) h.dy) h.nx ((holes_sq x).trans h.ny) (by omega))
  have second := ElevenFiveSixZ.weight_nonneg (orbit_shape (r := 11) g.dx g.dy g.nx g.ny (by omega))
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
    ← (r1 (k := 4) (by norm_num)).2.2.1, ← (r1 (k := 4) (by norm_num)).2.2.2.1] at second
  obtain ⟨⟨h0,hs⟩,⟨a0,az,wa⟩,b0,bz,wb,b1⟩ := overlap_relations ElevenFiveSixZ.classesValid (by decide) h (by omega) pos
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
  obtain ⟨e1,e2⟩ := slack_overlaps (k := 4) (r := 6) h (by omega) pos (2/5)
  rw [Coupled.third_overlaps h.dx, f1, f4] at ht
  have a01 := mode_a01 h.dx h.dy hd
  have a14 := mode_a14 h.dx h.dy hd
  have h02 := mode_h02 h.dx hd
  have b03 := mode_b03 h.dx g.dy hd
  have b04 := mode_b04 h.dx g.dy hd
  have b13 := mode_b13 h.dx g.dy hd
  obtain ⟨u,v,hu,hv,k⟩ := arithmetic (F := Fock.sq (wedge y x))
    (h := fun k => traceMoment 5 k y y) (a := fun k => traceMoment 5 k y x)
    (b := fun k => traceMoment 5 k y (third x y)) hF h0
    ((hs 5 (by norm_num)).trans h0) (hs 4 (by norm_num)) (hs 3 (by norm_num))
    a0 az wa' b0 bz (by exact_mod_cast b1) wb' a01 a14 h02 b03 b04 b13 (by norm_num at ht ⊢; linarith only [ht]) first second
  refine ⟨u,v,hu,hv,?_⟩
  rw [e1, e2]
  change _ ≤ factor 5 11 6 - _
  rw [f1]
  refine (le_of_eq ?_).trans k
  norm_num [f1, f2, f3]
  try ring

end
end B26.Color.ElevenFiveSix
