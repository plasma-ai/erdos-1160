module

public import Erdos1160.MixedOddThreeFixedSquareTail
public import Erdos1160.NormalSylowTwoThreeTail
import Erdos1160.LargeOddPartPartition

import all Erdos1160.MixedOddThreeFixedSquareTail
import Mathlib.Tactic.Ring

/-!
# A dyadic upper bound sufficient for the odd-part-three comparison
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- The quadratic correction required of the dyadic counts in this
odd-part-three comparison. -/
noncomputable def oddPartThreeDyadicExponent (n : ℕ) : ℝ :=
  (2 / 27 : ℝ) * n ^ 3 - (21 / 100 : ℝ) * n ^ 2

private theorem low_rank_dihedral_weight_le (N : FiniteGrp.{0}) {n : ℕ}
    (hn : 512 ≤ n) (hN : Nat.card N = 2 ^ n) (hd : 25 * Group.rank N ≤ 21 * n) :
    (gWith (HasNontrivialDihedralRotation N) (2 ^ n * 6) : ℝ) ≤
      (2 : ℝ) ^ ((529 / 1250 : ℝ) * n ^ 2 + 3 * (n : ℝ)) := by
  let d := Group.rank N
  let s := (Higman.glCard d).factorization 3
  have hcount : gWith (HasNontrivialDihedralRotation N) (2 ^ n * 6) ≤
      ((3 ^ s - 1) / 2) * (4 * (d + 1) * 2 ^ ((n + d) ^ 2 / 8) * 2 ^ n) := by
    simpa only [hN] using gWith_nontrivial_dihedral_rotation_fixed_square_le N hN
  have hs : (3 ^ s - 1) / 2 ≤ 2 ^ (2 * d) := calc
    _ ≤ 3 ^ s := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
    _ ≤ 4 ^ d := (Nat.pow_le_pow_left (by decide : 3 ≤ 4) _).trans
      (Nat.pow_le_pow_right (by decide) (Higman.factorization_glCard_three_le _))
    _ = _ := by rw [pow_mul]; rfl
  have hd' : d ≤ n := by omega
  have hmeta : 4 * (d + 1) ≤ 2 ^ (n / 4) := calc
    _ ≤ 32 * (n / 8 + 1) := by omega
    _ ≤ 32 * 2 ^ (n / 8) :=
      Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := n / 8)))
    _ = 2 ^ (5 + n / 8) := by rw [pow_add]; rfl
    _ ≤ _ := Nat.pow_le_pow_right Nat.two_pos (by omega)
  have hnat : gWith (HasNontrivialDihedralRotation N) (2 ^ n * 6) ≤
      2 ^ (2 * d + (n / 4 + (n + d) ^ 2 / 8 + n)) := by
    refine hcount.trans ?_
    simpa only [pow_add] using Nat.mul_le_mul hs
      (Nat.mul_le_mul_right (2 ^ n) (Nat.mul_le_mul_right (2 ^ ((n + d) ^ 2 / 8)) hmeta))
  have hdR : 25 * (d : ℝ) ≤ 21 * (n : ℝ) := by exact_mod_cast hd
  have h8 : ((n + d) ^ 2 / 8 : ℕ) * 8 ≤ (n + d) ^ 2 := Nat.div_mul_le_self _ _
  have h4 : (n / 4 : ℕ) * 4 ≤ n := Nat.div_mul_le_self _ _
  have h8R : (((n + d) ^ 2 / 8 : ℕ) : ℝ) * 8 ≤ ((n : ℝ) + d) ^ 2 := by exact_mod_cast h8
  have h4R : ((n / 4 : ℕ) : ℝ) * 4 ≤ (n : ℝ) := by exact_mod_cast h4
  have hsq : ((n : ℝ) + d) ^ 2 ≤ (46 / 25 * n) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity)
    linarith only [hdR]
  calc
    _ ≤ ((2 ^ (2 * d + (n / 4 + (n + d) ^ 2 / 8 + n)) : ℕ) : ℝ) := by exact_mod_cast hnat
    _ = (2 : ℝ) ^ ((2 * d + (n / 4 + (n + d) ^ 2 / 8 + n) : ℕ) : ℝ) := by
      rw [Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      nlinarith only [hsq, h4R, h8R, hdR, Nat.cast_nonneg (α := ℝ) n]

private theorem low_rank_dihedral_budget {n : ℕ} (hn : 512 ≤ n)
    (hpower : (g (2 ^ n) : ℝ) ≤ (2 : ℝ) ^ oddPartThreeDyadicExponent n) :
    4 * gWith (HasMixedFixedSquareRankCore n) (2 ^ n * 6) ≤ g (2 ^ (n + 3)) := by
  let W := (529 / 1250 : ℝ) * n ^ 2 + 3 * (n : ℝ)
  have hweight := mixed_fixed_square_rank_classes_le_of_weight n ((2 : ℝ) ^ W) (by positivity)
    (fun N hN hd => low_rank_dihedral_weight_le N hn hN hd)
  have hnR : (512 : ℝ) ≤ n := by exact_mod_cast hn
  have hbudget : 2 + oddPartThreeDyadicExponent n + W ≤ higmanExponent (n + 3) := by
    unfold oddPartThreeDyadicExponent higmanExponent W
    push_cast only [Nat.cast_add, Nat.cast_ofNat]
    nlinarith only [mul_nonneg (show 0 ≤ (n : ℝ) by positivity) (sub_nonneg.mpr hnR), hnR]
  have h : (4 : ℝ) * gWith (HasMixedFixedSquareRankCore n) (2 ^ n * 6) ≤ g (2 ^ (n + 3)) := calc
    _ ≤ 4 * ((2 : ℝ) ^ oddPartThreeDyadicExponent n * (2 : ℝ) ^ W) :=
      mul_le_mul_of_nonneg_left
        (hweight.trans (mul_le_mul_of_nonneg_right hpower (by positivity))) (by positivity)
    _ = (2 : ℝ) ^ (2 + oddPartThreeDyadicExponent n + W) := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2) (2 + oddPartThreeDyadicExponent n) W,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2) 2 (oddPartThreeDyadicExponent n)]
      norm_num [Real.rpow_natCast]
      ring
    _ ≤ _ := (Real.rpow_le_rpow_of_exponent_le (by norm_num) hbudget).trans
      (higman_lower_bound (by omega))
  exact_mod_cast h

private theorem normal_sylow_budget {a : ℕ} (ha : 513 ≤ a)
    (hpower : (g (2 ^ a) : ℝ) ≤ (2 : ℝ) ^ oddPartThreeDyadicExponent a) :
    4 * (2 ^ (2 * a) * g (2 ^ a)) ≤ g (2 ^ (a + 2)) := by
  have haR : (513 : ℝ) ≤ a := by exact_mod_cast ha
  have hbudget : 2 + 2 * (a : ℝ) + oddPartThreeDyadicExponent a ≤ higmanExponent (a + 2) := by
    unfold oddPartThreeDyadicExponent higmanExponent
    push_cast only [Nat.cast_add, Nat.cast_ofNat]
    nlinarith only [mul_nonneg (show 0 ≤ (a : ℝ) by positivity) (sub_nonneg.mpr haR), haR]
  have h : (4 : ℝ) * ((2 : ℝ) ^ (2 * a) * g (2 ^ a)) ≤ g (2 ^ (a + 2)) := calc
    _ ≤ 4 * ((2 : ℝ) ^ (2 * a) * (2 : ℝ) ^ oddPartThreeDyadicExponent a) := by gcongr
    _ = (2 : ℝ) ^ (2 + 2 * (a : ℝ) + oddPartThreeDyadicExponent a) := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      rw [← Real.rpow_natCast]
      push_cast only [Nat.cast_mul, Nat.cast_ofNat]
      norm_num [Real.rpow_natCast, pow_mul]
      ring
    _ ≤ _ := (Real.rpow_le_rpow_of_exponent_le (by norm_num) hbudget).trans
      (higman_lower_bound (by omega))
  exact_mod_cast h

/-- The odd-part-three comparison needs only the displayed quadratic
correction at the two dyadic core orders when the smaller exponent is at least 512. -/
theorem g_three_mul_two_pow_le_of_quadratic_dyadic_bound {n : ℕ} (hn : 512 ≤ n)
    (hcore : (g (2 ^ n) : ℝ) ≤ (2 : ℝ) ^ oddPartThreeDyadicExponent n)
    (hpower : (g (2 ^ (n + 1)) : ℝ) ≤ (2 : ℝ) ^ oddPartThreeDyadicExponent (n + 1)) :
    g (3 * 2 ^ (n + 1)) ≤ g (2 ^ (n + 3)) := by
  let a := n + 1
  let k := 3 * 2 ^ a
  let P (G : FiniteGrp.{0}) := ¬ HasNormalPrime 3 G ∧ ¬ HasNormalSylowTwo G
  have ha : 513 ≤ a := by omega
  have hnorm := normal_sylow_budget ha hpower
  have hthree : 4 * gWith (HasNormalPrime 3) k ≤ g (2 ^ (n + 3)) :=
    (Nat.mul_le_mul_left _ ((normal_three_classes_le a).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right Nat.two_pos (by omega : a ≤ 2 * a))))).trans hnorm
  have htwo : 4 * gWith HasNormalSylowTwo k ≤ g (2 ^ (n + 3)) := by
    have hcount := normal_sylow_two_three_classes_le_of_sylow_three_order a (3 ^ a)
      (fun _ hP S => card_sylow_three_mulAut_le_three_pow hP S)
    have hpow : (3 ^ a + 1) / 2 ≤ 2 ^ (2 * a) := calc
      _ ≤ 3 ^ a := by
        have hpos : 0 < (3 : ℕ) ^ a := by positivity
        omega
      _ ≤ 4 ^ a := Nat.pow_le_pow_left (by decide) _
      _ = _ := by rw [pow_mul]; rfl
    exact (Nat.mul_le_mul_left _ (hcount.trans (Nat.mul_le_mul_right _ hpow))).trans hnorm
  have hk : k = 2 ^ n * 6 := by
    dsimp only [k, a]
    rw [pow_succ]
    ring
  have hmixed : gWith P k ≤ gWith (HasHighMixedOddThreeCoreRank n) k +
      gWith (HasMixedFixedSquareRankCore n) k := by
    rw [hk]
    have hcov : classesWith P (2 ^ n * 6) ⊆
        classesWith (HasHighMixedOddThreeCoreRank n) (2 ^ n * 6) ∪
          classesWith (HasMixedFixedSquareRankCore n) (2 ^ n * 6) := by
      rintro _ ⟨G, ⟨hG, hthree', htwo'⟩, rfl⟩
      obtain ⟨d, _, hd⟩ := exists_hasMixedOddThreeCoreRank_of_both_nonnormal hG htwo' hthree'
      by_cases hr : 25 * d ≤ 21 * n
      · exact Or.inr ⟨G, ⟨hG, d, hr, hd⟩, rfl⟩
      · exact Or.inl ⟨G, ⟨hG, d, by omega, hd⟩, rfl⟩
    exact (Set.ncard_le_ncard hcov ((classesWith_finite _ _).union
      (classesWith_finite _ _))).trans (Set.ncard_union_le _ _)
  have hlow : 4 * gWith (HasMixedFixedSquareRankCore n) k ≤ g (2 ^ (n + 3)) := by
    rw [hk]
    exact low_rank_dihedral_budget hn hcore
  have hhigh : 4 * gWith (HasHighMixedOddThreeCoreRank n) k ≤ g (2 ^ (n + 3)) := by
    rw [hk]
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right Nat.two_pos (by omega : 2 ≤ n))).trans
      (weighted_mixed_odd_three_high_core_classes_253_le_higman n (by omega))
  have hodd : oddPart k = 3 := by
    dsimp only [k]
    rw [mul_comm 3, oddPart, Nat.ordCompl_pow_mul_of_not_dvd a Nat.prime_two (by decide : ¬ 2 ∣ 3)]
  have hsplit : g k = gWith (HasNormalPrime 3) k + gWith (fun G => ¬ HasNormalPrime 3 G) k := by
    simpa only [hodd, Nat.prime_three, true_and] using g_eq_normal_odd_prime_add_other k
  have hother : gWith (fun G => ¬ HasNormalPrime 3 G) k ≤ gWith HasNormalSylowTwo k + gWith P k := by
    simpa only [sum_singleton, P] using sum_nonnormal_three_classes_le_normal_two_add_neither {k}
  change g k ≤ g (2 ^ (n + 3))
  omega

end Erdos1160

/-- info: 'Erdos1160.g_three_mul_two_pow_le_of_quadratic_dyadic_bound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_three_mul_two_pow_le_of_quadratic_dyadic_bound
