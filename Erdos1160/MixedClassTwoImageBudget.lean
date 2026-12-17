module

public import Erdos1160.HigmanClassTwo
public import Erdos1160.Hypotheses
public import Erdos1160.MixedDihedralRankBudget
public import Erdos1160.DihedralBinaryKernelCount

import Mathlib.Tactic.Linarith

@[expose] public section

open CategoryTheory

namespace Erdos1160

/-- Binary kernels with central elementary squares and a bounded Frattini image. -/
def HasMixedClassTwoSmallImage (n : ℕ) (N : FiniteGrp.{0}) : Prop :=
  Higman.HasCentralElementarySquares N ∧
    Nat.card (frattiniQuotientMulAut N).range ≤ 2 ^ (7 * n ^ 2 / 36 - 4 * n)

/-- Exponent budget for extensions over the class-two kernels with small Frattini image. -/
def mixedClassTwoImageExponent (n : ℕ) : ℕ :=
  (7 * n ^ 2 / 36 - 4 * n) + n ^ 2 / 4 + 3 * n

private theorem rank_complement_product_le {d n : ℕ} (hd : d ≤ n) : d * (n - d) ≤ n ^ 2 / 4 := by
  let t := n - d
  have hs : d + t = n := Nat.add_sub_of_le hd
  have hsr : (d : ℝ) + t = n := by exact_mod_cast hs
  have hR : 4 * ((d : ℝ) * t) ≤ (n : ℝ) ^ 2 := by
    rw [← hsr]
    nlinarith only [sq_nonneg ((d : ℝ) - t)]
  have h : 4 * (d * t) ≤ n ^ 2 := by exact_mod_cast hR
  change d * t ≤ n ^ 2 / 4
  omega

/-- Mixed extensions over a fixed class-two kernel with small Frattini image
have a uniform exponential upper bound. -/
theorem mixed_class_two_small_image_fiber_le (n : ℕ) (N : FiniteGrp.{0})
    (hN : Nat.card N = 2 ^ n) (himage : HasMixedClassTwoSmallImage n N) [Fact (Nat.Prime 3)] :
    gWith (HasNontrivialDihedralRotation N) (2 ^ n * 6) ≤ 2 ^ mixedClassTwoImageExponent n := by
  let d := Group.rank N
  let s := d / 2 + (d / 2).factorial.factorization 3
  have hd : d ≤ n := rank_le_of_card_two_pow N hN
  have hs : s ≤ d := by
    change d / 2 + (d / 2).factorial.factorization 3 ≤ d
    rw [← Higman.factorization_glCard_three]
    exact Higman.factorization_glCard_three_le d
  have hthree : 3 ^ s ≤ 2 ^ (2 * n) := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_right (by decide : 0 < 3) (hs.trans hd)).trans
      (Nat.pow_le_pow_left (by decide : 3 ≤ (2 : ℕ) ^ 2) n)
  have hB : (3 ^ s - 1) / 2 ≤ (2 : ℕ) ^ (2 * n) := by
    exact ((Nat.div_le_self _ _).trans (Nat.sub_le _ _)).trans hthree
  have hC : Nat.card (frattiniQuotientMulAut N).range * 2 ^ (d * (n - d)) ≤
      2 ^ (7 * n ^ 2 / 36 - 4 * n) * 2 ^ (n ^ 2 / 4) :=
    Nat.mul_le_mul himage.2 (Nat.pow_le_pow_right (by decide) (rank_complement_product_le hd))
  have hf := gWith_nontrivial_dihedral_rotation_rank_le N hN
  rw [hN] at hf
  have hm := Nat.mul_le_mul hB (Nat.mul_le_mul hC
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le n 2)))
  refine hf.trans (hm.trans_eq ?_)
  rw [mixedClassTwoImageExponent, ← pow_add, ← pow_add, ← pow_add]
  congr 1
  omega

/-- The mixed extension budget fits the difference of the Higman exponents
for the class-two core count and the dyadic endpoint. -/
theorem mixed_class_two_image_exponent_le (n : ℕ) (hn : 256 ≤ n) :
    (mixedClassTwoImageExponent n : ℝ) ≤ higmanExponent (n + 3) - higmanExponent (n + 1) := by
  have hcut : 4 * n ≤ 7 * n ^ 2 / 36 := by
    have h : 144 * n ≤ 7 * n ^ 2 := by nlinarith only [Nat.mul_le_mul_right n hn]
    omega
  have ha : ((7 * n ^ 2 / 36 : ℕ) : ℝ) * 36 ≤ 7 * (n : ℝ) ^ 2 := by
    exact_mod_cast Nat.div_mul_le_self (7 * n ^ 2) 36
  have hb : ((n ^ 2 / 4 : ℕ) : ℝ) * 4 ≤ (n : ℝ) ^ 2 := by
    exact_mod_cast Nat.div_mul_le_self (n ^ 2) 4
  have hnr : (256 : ℝ) ≤ n := by exact_mod_cast hn
  unfold mixedClassTwoImageExponent higmanExponent
  push_cast [Nat.cast_sub hcut]
  nlinarith only [ha, hb, hnr]

end Erdos1160

/-- info: 'Erdos1160.mixed_class_two_small_image_fiber_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mixed_class_two_small_image_fiber_le
