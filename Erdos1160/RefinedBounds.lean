module

public import Erdos1160.FifteenTail
public import Erdos1160.HigmanCentralElementaryThirdLayerEightTail
public import Erdos1160.HigmanCentralElementaryThirdLayerRankOneEffective
public import Erdos1160.HigmanCentralElementaryThirdLayerSixteenTail
public import Erdos1160.HigmanCentralThirdLayerFourTail
public import Erdos1160.HigmanNoncentralEightFullActionTail
public import Erdos1160.HigmanNoncentralThirdLayerFourTail
public import Erdos1160.HigmanNoncentralThirdLayerTail
public import Erdos1160.LargeOddPartPartition
public import Erdos1160.LargeOddPartRemainder
public import Erdos1160.MixedOddThreeTailRemainder
public import Erdos1160.MixedOddThreeTotalBound
public import Erdos1160.NineSolvable
public import Erdos1160.NormalPrimeTail
public import Erdos1160.NormalSylowTwoThreeTail
public import Erdos1160.HigmanSmallCentralElementaryScalarTailUnion
public import Erdos1160.SmallPrimeTail
public import Erdos1160.SolvableNineFifteenTail
public import Erdos1160.TwoGroupCentralSquareCoverage
public import Erdos1160.TwoGroupExtremeRanks
public import Erdos1160.TwoGroupSmallThirdLayer

/-!
# The remaining 2-group ranks and odd-part families
-/

@[expose] public section

open CategoryTheory Finset

namespace Erdos1160

/-- The nonabelian groups of middle rank outside the previously counted families. -/
def NonabelianMiddleRankFamily (n : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ¬ IsAbelian G ∧
  ¬ (6 * Group.rank G ≤ n ∨ 5 * n ≤ 6 * Group.rank G) ∧
  ¬ (Higman.HasNoncentralSecondLayerAndThirdLayerOrderTwo G ∨
    Higman.HasNoncentralSecondLayerAndCentralThirdLayerOrderFour G ∨
    Higman.HasNoncentralSecondLayerAndCentralElementaryThirdLayerOrderEight G ∨
    Higman.HasNoncentralThirdLayerOrderFour G ∨
    Higman.HasNoncentralThirdLayerOrderEightFullAction G ∨
    Higman.HasNoncentralSecondLayerAndCentralElementaryThirdLayerOrderSixteen G ∨
    Higman.HasThirtyTwoOrWideCentralElementaryScalarAtLeastTwo n G ∨
    (∃ s, 4 ≤ s + 1 ∧ Higman.HasCentralElementaryThirdLayerRankOne s G ∧ n < 6 * Group.rank G)) ∧
  ¬ MiddleRankSmallThirdLayer n G ∧
  ¬ (exponentTwoLayer (⊤ : Subgroup G) ≤ Subgroup.center G)

/-- The remaining nonabelian count after removing the proved rank and
third-layer families and the groups with central first layer. -/
def NonabelianMiddleRankPowerBound (M C : ℕ) : Prop :=
  ∀ n, M ≤ n + 1 →
    (gWith (NonabelianMiddleRankFamily n) (2 ^ n) : ℝ) ≤ C * (2 : ℝ) ^ (higmanExponent (n + 1) - n)

private theorem gWith_le_add_of_cover (n : ℕ) {P Q R : FiniteGrp.{0} → Prop}
    (h : ∀ G, P G → Q G ∨ R G) : gWith P n ≤ gWith Q n + gWith R n := by
  have hcover : classesWith P n ⊆ classesWith Q n ∪ classesWith R n := by
    rintro _ ⟨G, ⟨hG, hp⟩, rfl⟩
    rcases h G hp with hq | hr
    · exact Or.inl ⟨G, ⟨hG, hq⟩, rfl⟩
    · exact Or.inr ⟨G, ⟨hG, hr⟩, rfl⟩
  exact (Set.ncard_le_ncard hcover ((classesWith_finite Q n).union
    (classesWith_finite R n))).trans (Set.ncard_union_le _ _)

/-- The extreme ranks, counted third-layer families, and small third layers each
use one term of the effective nonabelian count. The central first layer uses three. -/
theorem nonabelianPowerBound_of_middleRank {M C : ℕ} (hM : 257 ≤ M)
    (hmid : NonabelianMiddleRankPowerBound M C) : NonabelianPowerBound M (C + 6) := by
  intro n hn
  let E (G : FiniteGrp.{0}) := 6 * Group.rank G ≤ n ∨ 5 * n ≤ 6 * Group.rank G
  let B₂ := Higman.HasNoncentralSecondLayerAndThirdLayerOrderTwo
  let B₄ := Higman.HasNoncentralSecondLayerAndCentralThirdLayerOrderFour
  let B₈ := Higman.HasNoncentralSecondLayerAndCentralElementaryThirdLayerOrderEight
  let B₄' := Higman.HasNoncentralThirdLayerOrderFour
  let B₈' := Higman.HasNoncentralThirdLayerOrderEightFullAction
  let B₁₆ := Higman.HasNoncentralSecondLayerAndCentralElementaryThirdLayerOrderSixteen
  let B₃₂ := Higman.HasThirtyTwoOrWideCentralElementaryScalarAtLeastTwo n
  let B₁ (G : FiniteGrp.{0}) :=
    ∃ s, 4 ≤ s + 1 ∧ Higman.HasCentralElementaryThirdLayerRankOne s G ∧ n < 6 * Group.rank G
  let Bdeep (G : FiniteGrp.{0}) := B₈' G ∨ B₁₆ G ∨ B₃₂ G ∨ B₁ G
  let B (G : FiniteGrp.{0}) := B₂ G ∨ B₄ G ∨ B₈ G ∨ B₄' G ∨ Bdeep G
  let S := MiddleRankSmallThirdLayer n
  let Q (G : FiniteGrp.{0}) := exponentTwoLayer (⊤ : Subgroup G) ≤ Subgroup.center G
  let P (G : FiniteGrp.{0}) := ¬ IsAbelian G ∧ ¬ E G ∧ ¬ B G ∧ ¬ S G ∧ ¬ Q G
  have hcount : gWith (fun G => ¬ IsAbelian G) (2 ^ n) ≤
      gWith E (2 ^ n) + gWith B (2 ^ n) + gWith S (2 ^ n) + gWith Q (2 ^ n) + gWith P (2 ^ n) := by
    have hsplit (F R : FiniteGrp.{0} → Prop) :
        gWith R (2 ^ n) ≤ gWith F (2 ^ n) + gWith (fun G => R G ∧ ¬ F G) (2 ^ n) :=
      gWith_le_add_of_cover _ (fun G hr => by
        by_cases hf : F G
        · exact Or.inl hf
        · exact Or.inr ⟨hr, hf⟩)
    have he := hsplit E (fun G => ¬ IsAbelian G)
    have hb := hsplit B (fun G => ¬ IsAbelian G ∧ ¬ E G)
    have hs := hsplit S (fun G => ¬ IsAbelian G ∧ ¬ E G ∧ ¬ B G)
    have hq := hsplit Q (fun G => ¬ IsAbelian G ∧ ¬ E G ∧ ¬ B G ∧ ¬ S G)
    simp only [and_assoc, P] at hb hs hq ⊢
    omega
  have houter := extreme_rank_two_group_classes_le n (by omega)
  have hthird : (gWith B (2 ^ n) : ℝ) ≤ (2 : ℝ) ^ (higmanExponent (n + 1) - n) := by
    let A := higmanExponent (n + 1) - (n : ℝ)
    have htwo := Higman.gWith_noncentralSecondLayerAndThirdLayerOrderTwo_le_effective n (by omega)
    have hfour := Higman.gWith_noncentralSecondLayerAndCentralThirdLayerOrderFour_le_effective n
      (by omega)
    have height := Higman.gWith_noncentralSecondLayerAndCentralElementaryThirdLayerOrderEight_le_effective n
      (by omega)
    have hnoncentralFour := Higman.gWith_noncentralThirdLayerOrderFour_le_effective n (by omega)
    have hnoncentralEight := Higman.gWith_noncentralThirdLayerOrderEightFullAction_le_effective n (by omega)
    have hsixteen := Higman.gWith_noncentralSecondLayerAndCentralElementaryThirdLayerOrderSixteen_le_effective n
      (by omega)
    have hthirtytwo := Higman.gWith_thirtyTwoOrWideCentralElementaryScalarAtLeastTwo_le_effective n (by omega)
    have hrankOne := Higman.gWith_centralElementaryThirdLayerRankOneMiddle_le_effective n (by omega)
    have hsplitDeep := gWith_le_add_of_cover (2 ^ n) (P := Bdeep)
      (Q := B₈') (R := fun G => B₁₆ G ∨ B₃₂ G ∨ B₁ G) (fun _ h => h)
    have hsplitCentral := gWith_le_add_of_cover (2 ^ n)
      (Q := B₁₆) (R := fun G => B₃₂ G ∨ B₁ G) (fun _ h => h)
    have hsplitScalar := gWith_le_add_of_cover (2 ^ n) (Q := B₃₂) (R := B₁) (fun _ h => h)
    have hdeep : (gWith Bdeep (2 ^ n) : ℝ) ≤
        2 ^ (A - 9) + ((131 / 65536 : ℝ) * 2 ^ A + (2 ^ (A - 9) + 2 ^ (A - 10))) := by
      calc
        _ ≤ (gWith B₈' (2 ^ n) : ℝ) +
            (gWith B₁₆ (2 ^ n) + (gWith B₃₂ (2 ^ n) + gWith B₁ (2 ^ n))) := by
          exact_mod_cast hsplitDeep.trans (Nat.add_le_add_left
            (hsplitCentral.trans (Nat.add_le_add_left hsplitScalar _)) _)
        _ ≤ _ := add_le_add hnoncentralEight (add_le_add hsixteen (add_le_add hthirtytwo hrankOne))
    have hparts := gWith_le_add_of_cover (2 ^ n) (P := B)
      (Q := B₂) (R := fun G => B₄ G ∨ B₈ G ∨ B₄' G ∨ Bdeep G) (fun _ h => h)
    have hmore := gWith_le_add_of_cover (2 ^ n)
      (Q := B₄) (R := fun G => B₈ G ∨ B₄' G ∨ Bdeep G) (fun _ h => h)
    have hlast := gWith_le_add_of_cover (2 ^ n)
      (Q := B₈) (R := fun G => B₄' G ∨ Bdeep G) (fun _ h => h)
    have hnoncentral := gWith_le_add_of_cover (2 ^ n)
      (Q := B₄') (R := Bdeep) (fun _ h => h)
    have hsum := hparts.trans (Nat.add_le_add_left
      (hmore.trans (Nat.add_le_add_left
        (hlast.trans (Nat.add_le_add_left hnoncentral (gWith B₈ (2 ^ n)))) (gWith B₄ (2 ^ n))))
      (gWith B₂ (2 ^ n)))
    calc
      _ ≤ (gWith B₂ (2 ^ n) : ℝ) + (gWith B₄ (2 ^ n) + (gWith B₈ (2 ^ n) +
          (gWith B₄' (2 ^ n) + gWith Bdeep (2 ^ n)))) := by
        exact_mod_cast hsum
      _ ≤ (2 : ℝ) ^ (A - 9) + (2 ^ (A - 7) + (2 ^ (A - 8) +
          (2 ^ (A - 8) + (2 ^ (A - 9) + ((131 / 65536 : ℝ) * 2 ^ A +
            (2 ^ (A - 9) + 2 ^ (A - 10))))))) :=
        add_le_add htwo (add_le_add hfour (add_le_add height
          (add_le_add hnoncentralFour hdeep)))
      _ = (1603 / 65536 : ℝ) * 2 ^ A := by
        simp only [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_ofNat]
        ring
      _ ≤ _ := by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (by norm_num : (1603 / 65536 : ℝ) ≤ 1) (by positivity : 0 ≤ (2 : ℝ) ^ A)
  have hsmall := middle_rank_smallThirdLayer_classes_le n (by omega)
  have hcentral := central_firstLayer_classes_le_tail n (by omega)
  have hinner := hmid n hn
  let J := (2 : ℝ) ^ (higmanExponent (n + 1) - n)
  calc
    _ ≤ (gWith E (2 ^ n) : ℝ) + (gWith B (2 ^ n) : ℝ) + (gWith S (2 ^ n) : ℝ) +
        (gWith Q (2 ^ n) : ℝ) + (gWith P (2 ^ n) : ℝ) := by
      exact_mod_cast hcount
    _ ≤ J + J + J + 3 * J + (C : ℝ) * J :=
      add_le_add (add_le_add (add_le_add (add_le_add houter hthird) hsmall) hcentral) hinner
    _ = _ := by push_cast; unfold J; ring

/-- Among the two odd parts in the nonsolvable family, only fifteen contributes. -/
theorem nonsolvableNineFifteenBound_iff_oddPartFifteen (T : ℕ) :
    NonsolvableNineFifteenBound T ↔ ∀ m, T ≤ m →
      4 * (∑ n ∈ Ico 1 (2 ^ m) with oddPart n = 15, gWith (fun G => ¬ Group.IsSolvable G) n) ≤
        g (2 ^ m) := by
  unfold NonsolvableNineFifteenBound
  simp_rw [sum_nonsolvable_oddPart_nine_fifteen]

open Classical in
/-- The remaining large odd-part count after the verified families are removed. -/
def LargeOddPartRemainderBound (T : ℕ) : Prop :=
  ∀ m, T ≤ m →
    8 * (∑ n ∈ Ico 1 (2 ^ m) with 17 ≤ oddPart n ∧ ¬ (∃ a, PrimeCofactorChain a n),
      gWith (fun G => ¬ HasNormalSolvable (oddPart n) G ∧
        ¬ HasNormalSylowTwoWithNilpotentComplement (oddPart n) G) n) ≤ g (2 ^ m)

/-- The remaining odd-part counts for mixed groups with odd part three
and for groups with large odd part. -/
structure OddPartRemainders (T : ℕ) : Prop where
  three : MixedOddPartThreeRemainderBound T
  large : LargeOddPartRemainderBound T

/-- Assemble the five odd-part bounds at a cutoff with enough room for the
proved Sylow contributions. -/
theorem oddPartBounds_of_remainders {M C T : ℕ} (hpower : PowerUpperBound M C)
    (hT : 515 ≤ T) (hsmallPrime : smallPrimeTailCutoff M C ≤ T)
    (hsolvable : solvableNineFifteenKernelWeightCutoff M C 25 ≤ T)
    (hthree : 32 * C * C * 3 ^ (T - 2) ≤ 4 ^ (T - 2))
    (hlargeM : 56 * M ≤ 55 * T) (hlarge : 32 * C ≤ 2 ^ T)
    (hfifteen : NonsolvableNineFifteenBound T) (h : OddPartRemainders T) : OddPartBounds T := by
  have hcut := hsmallPrime
  simp only [smallPrimeTailCutoff, max_le_iff] at hcut
  have hsmall : Nat.log 2 (128 * C * C) + 2 ≤ T := by omega
  exact ⟨oddPartThreeBound_of_mixed_count hpower (by omega) (by omega) hsmall hthree
      (oddPartRemainders_three_of_mixed_tail_remainder hT h.three),
    fun m hm => smallPrimeOddPartBound_of_powerUpperBound hpower m (hsmallPrime.trans hm),
    fun m hm => solvableNineFifteenBound_of_powerUpperBound hpower m (hsolvable.trans hm),
    hfifteen, largeOddPartBound_of_prime_cofactor_remainder hpower (by omega) hlargeM hlarge h.large⟩

end Erdos1160

/-- info: 'Erdos1160.nonabelianPowerBound_of_middleRank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.nonabelianPowerBound_of_middleRank

/-- info: 'Erdos1160.oddPartBounds_of_remainders' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.oddPartBounds_of_remainders
