module

public import Erdos1160.HigmanBound
public import Erdos1160.MixedDihedralFixedSquareBound
public import Erdos1160.MixedOddThreeCoreRank
public import Erdos1160.MixedOddThreePrefixCount

/-!
# Finite mixed odd-part-three counts from the fixed-square estimate
-/

@[expose] public section

open CategoryTheory Finset GroupExtension

namespace Erdos1160

private theorem mixed_dihedral_fixed_square_uniform_le (N : Type) [Group N] [Finite N]
    {n : ℕ} (hN : Nat.card N = 2 ^ n) :
    gWith (HasNontrivialDihedralRotation N) (2 ^ n * 6) ≤ 2 ^ (n ^ 2 / 2 + 4 * n + 2) := by
  let d := Group.rank N
  let s := (Higman.glCard d).factorization 3
  have hd : d ≤ n := rank_le_of_card_two_pow N hN
  have hs : s ≤ n := (Higman.factorization_glCard_three_le d).trans hd
  have hrot : (3 ^ s - 1) / 2 ≤ 2 ^ (2 * n) := by
    rw [pow_mul]
    exact ((Nat.div_le_self _ _).trans (Nat.sub_le _ _)).trans
      ((Nat.pow_le_pow_right (by decide : 0 < 3) hs).trans
        (Nat.pow_le_pow_left (by decide) n))
  have hgen : 4 * (d + 1) ≤ 2 ^ (n + 2) := by
    have h := Nat.lt_two_pow_self (n := n)
    calc
      _ ≤ 4 * 2 ^ n := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by rw [pow_add]; ring
  have hquad : (n + d) ^ 2 / 8 ≤ n ^ 2 / 2 := by
    have hsq := Nat.pow_le_pow_left (show n + d ≤ 2 * n by omega) 2
    rw [mul_pow, show (2 : ℕ) ^ 2 = 4 by decide] at hsq
    have hf := Nat.div_mul_le_self ((n + d) ^ 2) 8
    omega
  calc
    _ ≤ ((3 ^ s - 1) / 2) * (4 * (d + 1) * 2 ^ ((n + d) ^ 2 / 8) * 2 ^ n) := by
      simpa only [hN] using gWith_nontrivial_dihedral_rotation_fixed_square_le N hN
    _ ≤ 2 ^ (2 * n) * (2 ^ (n + 2) * 2 ^ (n ^ 2 / 2) * 2 ^ n) :=
      Nat.mul_le_mul hrot (Nat.mul_le_mul_right _
        (Nat.mul_le_mul hgen (Nat.pow_le_pow_right (by decide) hquad)))
    _ = _ := by
      rw [← pow_add, ← pow_add, ← pow_add]
      congr 1
      omega

private theorem mixed_odd_three_classes_of_core_fixed_square_le (n : ℕ) :
    gWith (fun G => ¬ HasNormalPrime 3 G ∧ ¬ HasNormalSylowTwo G) (2 ^ n * 6) ≤
      g (2 ^ n) * 2 ^ (n ^ 2 / 2 + 4 * n + 2) := by
  let Q (G : FiniteGrp.{0}) := ∃ N : FiniteGrp.{0},
    Nat.card N = 2 ^ n ∧ HasNontrivialDihedralRotation N G
  have hcov : gWith (fun G => ¬ HasNormalPrime 3 G ∧ ¬ HasNormalSylowTwo G) (2 ^ n * 6) ≤
      gWith Q (2 ^ n * 6) := by
    apply Set.ncard_le_ncard _ (classesWith_finite _ _)
    apply Set.image_mono
    rintro G ⟨hG, hthree, htwo⟩
    obtain ⟨d, _, hd⟩ := exists_hasMixedOddThreeCoreRank_of_both_nonnormal hG htwo hthree
    obtain ⟨N, hN, _, hrot⟩ := has_nontrivial_dihedral_rotation_of_hasMixedOddThreeCoreRank hG hd
    exact ⟨hG, N, hN, hrot⟩
  refine hcov.trans (gWith_by_kernel_le (fun N E => HasNontrivialDihedralRotation N E) _ _ _ ?_ ?_)
  · rintro N N' E e ⟨S, l, h⟩
    refine ⟨changeKernel e S, DihedralLifts.withKernel l e, ?_⟩
    change (changeKernel e S).conjAct l.rotation ≠ 1
    rw [changeKernel_conjAct]
    exact fun he => h ((MulAut.congr e.symm).injective (he.trans (map_one _).symm))
  · exact fun N hN => mixed_dihedral_fixed_square_uniform_le N hN

/-- A fixed-square reflection count gives a uniform half-quadratic weight
on the binary kernels of the mixed odd-part-three classes. -/
theorem mixed_odd_three_classes_le_fixed_square_dyadic (a : ℕ) :
    gWith (fun G => ¬ HasNormalPrime 3 G ∧ ¬ HasNormalSylowTwo G) (3 * 2 ^ a) ≤
      g (2 ^ (a - 1)) * 2 ^ ((a - 1) ^ 2 / 2 + 4 * (a - 1) + 2) := by
  by_cases hsmall : a ≤ 1
  · rw [mixed_odd_three_classes_eq_zero_of_exponent_le_one a hsmall]
    exact Nat.zero_le _
  let n := a - 1
  have he : 3 * 2 ^ a = 2 ^ n * 6 := calc
    _ = 3 * 2 ^ (n + 1) := congrArg (fun j : ℕ => 3 * 2 ^ j) (by dsimp only [n]; omega)
    _ = _ := by rw [pow_succ]; ring
  rw [he]
  exact mixed_odd_three_classes_of_core_fixed_square_le n

private theorem mixed_odd_three_fixed_square_prefix_sum_le (L : ℕ) :
    (∑ a ∈ range (L + 2),
      gWith (fun G => ¬ HasNormalPrime 3 G ∧ ¬ HasNormalSylowTwo G) (3 * 2 ^ a)) ≤
      (L + 2) * (g (2 ^ L) * 2 ^ (L ^ 2 / 2 + 4 * L + 2)) := by
  calc
    _ ≤ ∑ _a ∈ range (L + 2), g (2 ^ L) * 2 ^ (L ^ 2 / 2 + 4 * L + 2) := by
      apply sum_le_sum
      intro a ha
      have haL : a - 1 ≤ L := by
        have := mem_range.mp ha
        omega
      apply (mixed_odd_three_classes_le_fixed_square_dyadic a).trans
      exact Nat.mul_le_mul (g_pow_mono haL) (Nat.pow_le_pow_right (by decide) (by gcongr))
    _ = _ := by simp

private theorem mixed_odd_three_fixed_square_prefix_le_of_gap {M C L m A : ℕ}
    (hpower : PowerUpperBound M C) (hM : M ≤ L + 1) (hm : 7 ≤ m)
    (hconst : 128 * (L + 2) * C ≤ 2 ^ A)
    (hgap : higmanExponent (L + 1) + ((L ^ 2 / 2 + 4 * L + 2 : ℕ) : ℝ) - L + A ≤
      higmanExponent m) :
    128 * (∑ a ∈ range (L + 2),
      gWith (fun G => ¬ HasNormalPrime 3 G ∧ ¬ HasNormalSylowTwo G) (3 * 2 ^ a)) ≤
      g (2 ^ m) := by
  let W := L ^ 2 / 2 + 4 * L + 2
  have hcoeff : (128 : ℝ) * ((L : ℝ) + 2) * C ≤ 2 ^ A := by exact_mod_cast hconst
  have hreal : (128 : ℝ) * ((L : ℝ) + 2) * (g (2 ^ L) : ℝ) * 2 ^ W ≤ (g (2 ^ m) : ℝ) := by
    calc
      _ ≤ 128 * ((L : ℝ) + 2) * (C * (2 : ℝ) ^ (higmanExponent (L + 1) - L)) * 2 ^ W := by
        gcongr
        exact hpower L hM
      _ = (128 * ((L : ℝ) + 2) * C) * ((2 : ℝ) ^ (higmanExponent (L + 1) - L) * 2 ^ W) := by
        ac_rfl
      _ ≤ (2 : ℝ) ^ A * ((2 : ℝ) ^ (higmanExponent (L + 1) - L) * 2 ^ W) := by gcongr
      _ = (2 : ℝ) ^ (higmanExponent (L + 1) + (W : ℝ) - L + A) := by
        rw [show higmanExponent (L + 1) + (W : ℝ) - L + A =
          (A : ℝ) + ((higmanExponent (L + 1) - L) + (W : ℝ)) by ring]
        simp only [Real.rpow_add two_pos, Real.rpow_natCast]
      _ ≤ (2 : ℝ) ^ higmanExponent m := Real.rpow_le_rpow_of_exponent_le (by norm_num) hgap
      _ ≤ _ := higman_lower_bound hm
  have hnat : 128 * (L + 2) * g (2 ^ L) * 2 ^ W ≤ g (2 ^ m) := by exact_mod_cast hreal
  apply (Nat.mul_le_mul_left 128 (mixed_odd_three_fixed_square_prefix_sum_le L)).trans
  simpa only [Nat.mul_assoc] using hnat

/-- The mixed odd-part-three prefix with core exponents at most 252
fits the factor-128 budget at dyadic exponent 256. -/
theorem mixed_odd_three_fixed_square_prefix_252_le (hpower : PowerUpperBound 56 16) :
    128 * (∑ a ∈ range (252 + 2),
      gWith (fun G => ¬ HasNormalPrime 3 G ∧ ¬ HasNormalSylowTwo G) (3 * 2 ^ a)) ≤
      g (2 ^ 256) :=
  mixed_odd_three_fixed_square_prefix_le_of_gap (L := 252) (A := 19)
    hpower (by decide) (by decide) (by decide) (by norm_num [higmanExponent])

end Erdos1160

/-- info: 'Erdos1160.mixed_odd_three_fixed_square_prefix_252_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mixed_odd_three_fixed_square_prefix_252_le
