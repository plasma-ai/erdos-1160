module

public import Erdos1160.HigmanClassTwoTailContribution
public import Erdos1160.MixedClassTwoImageBudget
public import Erdos1160.MixedExtremeRankTail
public import Erdos1160.MixedOddThreeCoreRank
public import Erdos1160.PowerMonotone
public import Erdos1160.RestrictedKernelCount

@[expose] public section

open CategoryTheory GroupExtension

namespace Erdos1160

/-- Mixed odd-part-three groups with a class-two core of bounded Frattini image. -/
def HasMixedClassTwoSmallImageCore (n : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ¬ HasNormalSylowTwo G ∧ ¬ HasNormalPrime 3 G ∧
    ∃ P : Sylow 2 G, Nat.card (P : Subgroup G).normalCore = 2 ^ n ∧
      HasMixedClassTwoSmallImage n (FiniteGrp.of (P : Subgroup G).normalCore)

private theorem mixed_class_two_small_image_core_count_le (n : ℕ) [Fact (Nat.Prime 3)] :
    gWith (HasMixedClassTwoSmallImageCore n) (2 ^ n * 6) ≤
      gWith (HasMixedClassTwoSmallImage n) (2 ^ n) * 2 ^ mixedClassTwoImageExponent n := by
  let Q (G : FiniteGrp.{0}) := ∃ N : FiniteGrp.{0}, Nat.card N = 2 ^ n ∧
    HasMixedClassTwoSmallImage n N ∧ HasNontrivialDihedralRotation N G
  have hcov : gWith (HasMixedClassTwoSmallImageCore n) (2 ^ n * 6) ≤ gWith Q (2 ^ n * 6) := by
    apply Set.ncard_le_ncard _ (classesWith_finite _ _)
    apply Set.image_mono
    rintro G ⟨hG, ht, hs, P, hP, hsmall⟩
    exact ⟨hG, FiniteGrp.of (P : Subgroup G).normalCore, hP, hsmall,
      has_nontrivial_dihedral_rotation_of_both_nonnormal_on_core hG ht hs P⟩
  apply hcov.trans
  apply gWith_by_restricted_kernel_le (HasMixedClassTwoSmallImage n)
    (fun N E => HasNontrivialDihedralRotation N E)
  · rintro N N' E e ⟨S, d, h⟩
    refine ⟨changeKernel e S, DihedralLifts.withKernel d e, ?_⟩
    change (changeKernel e S).conjAct d.rotation ≠ 1
    rw [changeKernel_conjAct]
    exact fun he => h ((MulAut.congr e.symm).injective (he.trans (map_one _).symm))
  · intro N hN hR
    exact mixed_class_two_small_image_fiber_le n N hN hR

/-- The mixed class-two core family with bounded image fits the dyadic Higman
budget with an exponential saving. -/
theorem mixed_class_two_small_image_core_classes_le (n : ℕ) (hn : 256 ≤ n) :
    (gWith (HasMixedClassTwoSmallImageCore n) (2 ^ n * 6) : ℝ) ≤
      (2 : ℝ) ^ (higmanExponent (n + 3) - n) := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hsub : gWith (HasMixedClassTwoSmallImage n) (2 ^ n) ≤
      gWith (fun G => Higman.HasCentralElementarySquares G) (2 ^ n) := by
    apply Set.ncard_le_ncard _ (classesWith_finite _ _)
    apply Set.image_mono
    exact fun _ ⟨hG, h⟩ => ⟨hG, h.1⟩
  have hcount : (gWith (HasMixedClassTwoSmallImage n) (2 ^ n) : ℝ) ≤
      (2 : ℝ) ^ (higmanExponent (n + 1) - n) :=
    (by exact_mod_cast hsub : (gWith (HasMixedClassTwoSmallImage n) (2 ^ n) : ℝ) ≤ _).trans
      (Higman.central_elementary_square_count_le_tail hn)
  calc
    _ ≤ (gWith (HasMixedClassTwoSmallImage n) (2 ^ n) : ℝ) *
          (2 : ℝ) ^ mixedClassTwoImageExponent n := by
      exact_mod_cast mixed_class_two_small_image_core_count_le n
    _ ≤ (2 : ℝ) ^ (higmanExponent (n + 1) - n) * (2 : ℝ) ^ mixedClassTwoImageExponent n :=
      mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = (2 : ℝ) ^ (higmanExponent (n + 1) - n + mixedClassTwoImageExponent n) := by
      rw [Real.rpow_add (by norm_num : 0 < (2 : ℝ)), Real.rpow_natCast]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith only [mixed_class_two_image_exponent_le n hn])

/-- The next dyadic endpoint dominates the restricted mixed count even
after weighting by the binary kernel order. -/
theorem weighted_mixed_class_two_small_image_core_classes_le (n : ℕ) (hn : 256 ≤ n) :
    2 ^ n * gWith (HasMixedClassTwoSmallImageCore n) (2 ^ n * 6) ≤ g (2 ^ (n + 3)) := by
  have h : (2 : ℝ) ^ n * (gWith (HasMixedClassTwoSmallImageCore n) (2 ^ n * 6) : ℝ) ≤
      (g (2 ^ (n + 3)) : ℝ) := by
    calc
      _ ≤ (2 : ℝ) ^ n * (2 : ℝ) ^ (higmanExponent (n + 3) - n) :=
        mul_le_mul_of_nonneg_left (mixed_class_two_small_image_core_classes_le n hn) (by positivity)
      _ = (2 : ℝ) ^ higmanExponent (n + 3) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : 0 < (2 : ℝ))]
        congr 1
        ring
      _ ≤ _ := higman_lower_bound (by omega)
  exact_mod_cast h

/-- The union of the extreme-rank and small-image class-two regions still fits
the dyadic count after an exponential weighting. -/
theorem weighted_mixed_rank_or_class_two_small_image_classes_le (n : ℕ) (hn : 512 ≤ n) :
    2 ^ (n - 1) * gWith (fun G => HasExtremeMixedOddThreeCoreRank n G ∨
      HasMixedClassTwoSmallImageCore n G) (2 ^ n * 6) ≤ g (2 ^ (n + 3)) := by
  let k := 2 ^ n * 6
  let A := classesWith (HasExtremeMixedOddThreeCoreRank n) k
  let B := classesWith (HasMixedClassTwoSmallImageCore n) k
  let C := classesWith (fun G => HasExtremeMixedOddThreeCoreRank n G ∨
    HasMixedClassTwoSmallImageCore n G) k
  have hcover : C ⊆ A ∪ B := by
    rintro _ ⟨G, ⟨hG, h | h⟩, rfl⟩
    · exact Or.inl ⟨G, ⟨hG, h⟩, rfl⟩
    · exact Or.inr ⟨G, ⟨hG, h⟩, rfl⟩
  have hcard : C.ncard ≤ A.ncard + B.ncard :=
    (Set.ncard_le_ncard hcover ((classesWith_finite _ _).union
      (classesWith_finite _ _))).trans (Set.ncard_union_le _ _)
  have h := calc
    2 ^ n * C.ncard ≤ 2 ^ n * (A.ncard + B.ncard) := Nat.mul_le_mul_left _ hcard
    _ = 2 ^ n * A.ncard + 2 ^ n * B.ncard := Nat.mul_add _ _ _
    _ ≤ g (2 ^ (n + 3)) + g (2 ^ (n + 3)) := Nat.add_le_add
      (weighted_mixed_odd_three_extreme_core_classes_le n hn)
      (weighted_mixed_class_two_small_image_core_classes_le n (by omega))
    _ = 2 * g (2 ^ (n + 3)) := (two_mul _).symm
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
  rw [hpow, mul_assoc] at h
  exact Nat.le_of_mul_le_mul_left h (by decide)

/-- Summing the two mixed regions over all sufficiently large orders below
a fixed dyadic endpoint still leaves a uniform exponential saving. -/
theorem mul_sum_mixed_rank_or_class_two_small_image_le (m : ℕ) (hm : 515 ≤ m) :
    2 ^ 510 * (∑ n ∈ Finset.Icc 512 (m - 3), gWith
      (fun G => HasExtremeMixedOddThreeCoreRank n G ∨ HasMixedClassTwoSmallImageCore n G)
      (2 ^ n * 6)) ≤ g (2 ^ m) := by
  let k := m - 3
  let F (n : ℕ) := gWith (fun G => HasExtremeMixedOddThreeCoreRank n G ∨
    HasMixedClassTwoSmallImageCore n G) (2 ^ n * 6)
  have hk : 512 ≤ k := by dsimp [k]; omega
  have hreverse : (∑ n ∈ Finset.Icc 512 k, (2 : ℕ) ^ (k - n)) =
      ∑ r ∈ Finset.range (k - 511), (2 : ℕ) ^ r := by
    symm
    refine Finset.sum_bij (fun i _ => k - i) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_range, Finset.mem_Icc] at hi ⊢
      omega
    · intro i hi j hj hij
      simp only [Finset.mem_range] at hi hj
      omega
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      exact ⟨k - j, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i hi
      simp only [Finset.mem_range] at hi
      congr 1
      omega
  have hgeom (r : ℕ) : (∑ i ∈ Finset.range r, (2 : ℕ) ^ i) < 2 ^ r := by
    induction r with
    | zero => simp
    | succ r hr =>
      rw [Finset.sum_range_succ, pow_succ]
      omega
  have hterm (n : ℕ) (hn : n ∈ Finset.Icc 512 k) :
      2 ^ (k - 1) * F n ≤ 2 ^ (k - n) * g (2 ^ m) := by
    rw [Finset.mem_Icc] at hn
    have hb := weighted_mixed_rank_or_class_two_small_image_classes_le n hn.1
    have hm' : n + 3 ≤ m := by dsimp [k] at hn; omega
    calc
      _ = 2 ^ (k - n) * (2 ^ (n - 1) * F n) := by
        rw [← mul_assoc, ← pow_add, show k - n + (n - 1) = k - 1 by omega]
      _ ≤ _ := Nat.mul_le_mul_left _ (hb.trans (g_pow_mono hm'))
  have hsum : 2 ^ (k - 1) * (∑ n ∈ Finset.Icc 512 k, F n) ≤
      2 ^ (k - 511) * g (2 ^ m) := by
    calc
      _ = ∑ n ∈ Finset.Icc 512 k, 2 ^ (k - 1) * F n := Finset.mul_sum _ _ _
      _ ≤ ∑ n ∈ Finset.Icc 512 k, 2 ^ (k - n) * g (2 ^ m) := Finset.sum_le_sum hterm
      _ = (∑ n ∈ Finset.Icc 512 k, 2 ^ (k - n)) * g (2 ^ m) := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := by rw [hreverse]; exact Nat.mul_le_mul_right _ (hgeom _).le
  have hfactor : (2 : ℕ) ^ (k - 1) = 2 ^ (k - 511) * 2 ^ 510 := by
    rw [← pow_add, show k - 511 + 510 = k - 1 by omega]
  rw [hfactor, mul_assoc] at hsum
  exact Nat.le_of_mul_le_mul_left hsum (Nat.two_pow_pos _)

end Erdos1160

/-- info: 'Erdos1160.weighted_mixed_class_two_small_image_core_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.weighted_mixed_class_two_small_image_core_classes_le

/-- info: 'Erdos1160.weighted_mixed_rank_or_class_two_small_image_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.weighted_mixed_rank_or_class_two_small_image_classes_le

/-- info: 'Erdos1160.mul_sum_mixed_rank_or_class_two_small_image_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_sum_mixed_rank_or_class_two_small_image_le
