module

public import Erdos1160.MixedDihedralFixedSquareBound
public import Erdos1160.MixedHighRankTail
public import Erdos1160.RestrictedKernelCount
public import Erdos1160.Hypotheses
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith

/-!
# The mixed odd-part-three tail from its fixed-square kernel count
-/

@[expose] public section

open GroupExtension

namespace Erdos1160

private def HasMixedFixedSquareRankCore (n : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ d : ℕ, 25 * d ≤ 21 * n ∧ HasMixedOddThreeCoreRank n d G

private theorem mixed_fixed_square_rank_classes_le_of_weight (n : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hweight : ∀ (N : FiniteGrp.{0}), Nat.card N = 2 ^ n → 25 * Group.rank N ≤ 21 * n →
      (gWith (HasNontrivialDihedralRotation N) (2 ^ n * 6) : ℝ) ≤ B) :
    (gWith (HasMixedFixedSquareRankCore n) (2 ^ n * 6) : ℝ) ≤ (g (2 ^ n) : ℝ) * B := by
  let R (N : FiniteGrp.{0}) := 25 * Group.rank N ≤ 21 * n
  let P (G : FiniteGrp.{0}) := ∃ N : FiniteGrp.{0}, Nat.card N = 2 ^ n ∧
    R N ∧ HasNontrivialDihedralRotation N G
  have hcov : gWith (HasMixedFixedSquareRankCore n) (2 ^ n * 6) ≤ gWith P (2 ^ n * 6) := by
    apply Set.ncard_le_ncard _ (classesWith_finite _ _)
    apply Set.image_mono
    rintro G ⟨hG, d, hd, hr⟩
    obtain ⟨N, hN, hrank, hrot⟩ := has_nontrivial_dihedral_rotation_of_hasMixedOddThreeCoreRank hG hr
    exact ⟨hG, N, hN, by simpa only [R, hrank], hrot⟩
  have hcount : gWith P (2 ^ n * 6) ≤ gWith R (2 ^ n) * ⌊B⌋₊ := by
    apply gWith_by_restricted_kernel_le R (fun N E => HasNontrivialDihedralRotation N E)
    · rintro N N' E e ⟨S, d, h⟩
      refine ⟨changeKernel e S, DihedralLifts.withKernel d e, ?_⟩
      change (changeKernel e S).conjAct d.rotation ≠ 1
      rw [changeKernel_conjAct]
      exact fun he => h ((MulAut.congr e.symm).injective (he.trans (map_one _).symm))
    · intro N hN hR
      exact Nat.le_floor (hweight N hN hR)
  have hR : gWith R (2 ^ n) ≤ g (2 ^ n) := by
    apply Set.ncard_le_ncard _ (classes_finite _)
    apply Set.image_mono
    exact fun _ h => h.1
  have hnat := hcov.trans (hcount.trans (Nat.mul_le_mul_right _ hR))
  calc
    _ ≤ (g (2 ^ n) : ℝ) * (⌊B⌋₊ : ℝ) := by exact_mod_cast hnat
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.floor_le hB) (by positivity)

private theorem mixed_fixed_square_rank_classes_le (n : ℕ) (hn : 253 ≤ n) :
    (gWith (HasMixedFixedSquareRankCore n) (2 ^ n * 6) : ℝ) ≤
      (g (2 ^ n) : ℝ) *
        (2 : ℝ) ^ (higmanExponent (n + 3) - higmanExponent (n + 1) - 2 * (n : ℝ)) :=
  mixed_fixed_square_rank_classes_le_of_weight n _ (by positivity)
    (fun N hN hd => gWith_nontrivial_dihedral_rotation_fixed_square_253_le N hN hn hd)

/-- The first binary core exponent covered by the effective mixed count. -/
def mixedFixedSquareTailCutoff (M C : ℕ) : ℕ := max 257 (max M (Nat.clog 2 C))

/-- The fixed-square estimate covers the ranks below the previously
verified high-rank region. Their union gives a weighted bound on every
mixed group of the given order. -/
theorem weighted_mixed_odd_three_classes_le_of_powerUpperBound_of_core_exponent {M C n : ℕ}
    (hpower : PowerUpperBound M C) (hn : 253 ≤ n) (hM : M ≤ n + 1) (hC : C ≤ 2 ^ n) :
    2 ^ (n - 1) * gWith (fun G => ¬ HasNormalPrime 3 G ∧ ¬ HasNormalSylowTwo G)
      (2 ^ n * 6) ≤ g (2 ^ (n + 3)) := by
  have hCR : (C : ℝ) ≤ (2 : ℝ) ^ (n : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hC
  have hKernel : (g (2 ^ n) : ℝ) ≤ (2 : ℝ) ^ higmanExponent (n + 1) := by
    have h := (hpower n hM).trans (mul_le_mul_of_nonneg_right hCR (by positivity))
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)] at h
    simpa only [add_sub_cancel] using h
  have hfixedR : (2 : ℝ) ^ n * (gWith (HasMixedFixedSquareRankCore n) (2 ^ n * 6) : ℝ) ≤
      (g (2 ^ (n + 3)) : ℝ) := by
    let B := (2 : ℝ) ^ (higmanExponent (n + 3) - higmanExponent (n + 1) - 2 * (n : ℝ))
    have h := (mixed_fixed_square_rank_classes_le n hn).trans
      (mul_le_mul_of_nonneg_right hKernel (show 0 ≤ B by positivity))
    calc
      _ ≤ (2 : ℝ) ^ n * ((2 : ℝ) ^ higmanExponent (n + 1) * B) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ = (2 : ℝ) ^ (higmanExponent (n + 3) - (n : ℝ)) := by
        dsimp only [B]
        rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1
        ring
      _ ≤ (2 : ℝ) ^ higmanExponent (n + 3) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
          have hn0 : 0 ≤ (n : ℝ) := by positivity
          linarith only [hn0])
      _ ≤ _ := higman_lower_bound (by omega)
  have hfixed : 2 ^ n * gWith (HasMixedFixedSquareRankCore n) (2 ^ n * 6) ≤ g (2 ^ (n + 3)) := by
    exact_mod_cast hfixedR
  let Q (G : FiniteGrp.{0}) := ¬ HasNormalPrime 3 G ∧ ¬ HasNormalSylowTwo G
  let k := 2 ^ n * 6
  let X := classesWith Q k
  let A := classesWith (HasHighMixedOddThreeCoreRank n) k
  let B := classesWith (HasMixedFixedSquareRankCore n) k
  have hcov : X ⊆ A ∪ B := by
    rintro _ ⟨G, ⟨hG, hthree, htwo⟩, rfl⟩
    obtain ⟨d, _, hd⟩ := exists_hasMixedOddThreeCoreRank_of_both_nonnormal hG htwo hthree
    by_cases hr : 25 * d ≤ 21 * n
    · exact Or.inr ⟨G, ⟨hG, d, hr, hd⟩, rfl⟩
    · exact Or.inl ⟨G, ⟨hG, d, by omega, hd⟩, rfl⟩
  have hcard : X.ncard ≤ A.ncard + B.ncard :=
    (Set.ncard_le_ncard hcov ((classesWith_finite _ _).union (classesWith_finite _ _))).trans
      (Set.ncard_union_le _ _)
  have hsum : 2 ^ n * X.ncard ≤ 2 * g (2 ^ (n + 3)) := by
    calc
      _ ≤ 2 ^ n * (A.ncard + B.ncard) := Nat.mul_le_mul_left _ hcard
      _ = 2 ^ n * A.ncard + 2 ^ n * B.ncard := Nat.mul_add _ _ _
      _ ≤ g (2 ^ (n + 3)) + g (2 ^ (n + 3)) := Nat.add_le_add
        (weighted_mixed_odd_three_high_core_classes_253_le_higman n hn) hfixed
      _ = _ := (two_mul _).symm
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
  rw [hpow, mul_assoc] at hsum
  exact Nat.le_of_mul_le_mul_left hsum (by decide)

/-- The standard effective cutoff provides the numerical inputs of the
weighted mixed count. -/
theorem weighted_mixed_odd_three_classes_le_of_powerUpperBound {M C n : ℕ}
    (hpower : PowerUpperBound M C) (hn : mixedFixedSquareTailCutoff M C ≤ n) :
    2 ^ (n - 1) * gWith (fun G => ¬ HasNormalPrime 3 G ∧ ¬ HasNormalSylowTwo G)
      (2 ^ n * 6) ≤ g (2 ^ (n + 3)) := by
  simp only [mixedFixedSquareTailCutoff, max_le_iff] at hn
  have hC : C ≤ 2 ^ n := (Nat.le_pow_clog (by decide : 1 < 2) C).trans
    (Nat.pow_le_pow_right (by decide) hn.2.2)
  exact weighted_mixed_odd_three_classes_le_of_powerUpperBound_of_core_exponent hpower
    (by omega) (by omega) hC

end Erdos1160

/-- info: 'Erdos1160.weighted_mixed_odd_three_classes_le_of_powerUpperBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.weighted_mixed_odd_three_classes_le_of_powerUpperBound

/-- info: 'Erdos1160.weighted_mixed_odd_three_classes_le_of_powerUpperBound_of_core_exponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.weighted_mixed_odd_three_classes_le_of_powerUpperBound_of_core_exponent
