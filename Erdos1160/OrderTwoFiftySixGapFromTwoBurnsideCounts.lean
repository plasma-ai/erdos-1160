module

public import Erdos1160.OrderTwoFiftySixFourFourBurnsideLower
public import Erdos1160.OrderTwoFiftySixGapFromBurnside

import all Erdos1160.OrderFiveHundredTwelveDisjointLower
import all Erdos1160.OrderTwoFiftySixGapFromBurnside

/-!
# The order-256 gap from two quadratic Burnside counts

After excluding doubles in ranks four and five, the retained classes
in ranks three, six, and seven contribute separately.
-/

@[expose] public section

open Finset CategoryTheory

namespace Erdos1160.Higman

open Classical in
private noncomputable def rankFourClasses : Finset (Quotient (isIsomorphicSetoid FiniteGrp.{0})) :=
  (spanning 4 4).image (hclass 4 4)

private def retainedRankFour : Set (Quotient (isIsomorphicSetoid FiniteGrp.{0})) :=
  (↑rankFourClasses : Set _) ∩ outsideDoubleClasses 8

open Classical in
private noncomputable def threeRetainedRanks :
    Finset (Quotient (isIsomorphicSetoid FiniteGrp.{0})) :=
  ({3, 6, 7} : Finset ℕ).biUnion (fun d => spanningWithoutBadClasses d (8 - d))

private theorem other_three_rank {d : ℕ} (hd : d ∈ ({3, 6, 7} : Finset ℕ)) :
    d + (8 - d) = 8 ∧ d ≠ 4 ∧ d ≠ 5 := by
  simp only [mem_insert, mem_singleton] at hd
  rcases hd with rfl | rfl | rfl <;> decide

private theorem three_retained_ranks_subset :
    (↑threeRetainedRanks : Set _) ⊆ outsideDoubleClasses 8 := by
  classical
  unfold threeRetainedRanks
  rw [coe_biUnion]
  refine Set.iUnion₂_subset (fun d hd => ?_)
  have h := spanningWithoutBadClasses_subset d (8 - d)
  rw [(other_three_rank (mem_coe.mp hd)).1] at h
  exact h

private theorem retained_rank_four_finite : retainedRankFour.Finite :=
  rankFourClasses.finite_toSet.inter_of_left _

private theorem count_four_after_exclusion {a b c e : ℕ} (hsplit : a + b = c) (ha : a ≤ e)
    (hc : 3308 ≤ c) : 3308 ≤ b + e := by
  omega

open Classical in
private theorem retained_rank_four_count {B : ℕ}
    (hB : #((spanning 3 4).image (hclass 3 4)) ≤ B) :
    3308 ≤ retainedRankFour.ncard + B := by
  let W := doubleClass '' (cls '' {G : FiniteGrp.{0} | Nat.card G = 128})
  have hdiff : retainedRankFour = (↑rankFourClasses : Set _) \ W :=
    spanning_classes_inter_outsideDoubleClasses (d := 4) (k := 4) (m := 8) (by decide)
  have hsplit := Set.ncard_inter_add_ncard_sdiff_eq_ncard (↑rankFourClasses : Set _) W
    rankFourClasses.finite_toSet
  rw [← hdiff, Set.ncard_coe_finset] at hsplit
  have hcount : ((↑rankFourClasses : Set _) ∩ W).ncard ≤ B :=
    (card_doubled_higman_classes_le 4 4 128).trans hB
  exact count_four_after_exclusion hsplit hcount order256_higman_four_four_classes_ge_3308

private theorem three_retained_ranks_count : 38 ≤ #threeRetainedRanks := by
  classical
  have hdisj : ((↑({3, 6, 7} : Finset ℕ)) : Set ℕ).PairwiseDisjoint
      (fun d => spanningWithoutBadClasses d (8 - d)) := by
    intro d hd d' hd' hdd'
    exact (spanning_images_disjoint hdd').mono
      (spanningWithoutBadClasses_subset_spanning _ _) (spanningWithoutBadClasses_subset_spanning _ _)
  unfold threeRetainedRanks
  rw [card_biUnion hdisj, sum_insert (by decide), sum_insert (by decide), sum_singleton]
  simp only [Nat.reduceSub]
  exact Nat.le_trans
    (show 38 ≤ (0 + 1) + ((35 + 1) + (0 + 1)) by decide)
    (Nat.add_le_add (retained_higman_classes_lower 3 5 0 (by decide) (by decide +kernel))
      (Nat.add_le_add (retained_higman_classes_lower 6 2 35 (by decide) (by decide +kernel))
        (retained_higman_classes_lower 7 1 0 (by decide) (by decide +kernel))))

set_option maxRecDepth 1024 in
open Classical in
private theorem three_retained_ranks_disjoint {d k : ℕ} (h3 : d ≠ 3)
    (h6 : d ≠ 6) (h7 : d ≠ 7) :
    Disjoint (↑threeRetainedRanks : Set _)
      ((↑((spanning d k).image (hclass d k)) : Set _) ∩ outsideDoubleClasses 8) := by
  refine Set.disjoint_left.mpr fun x hxU hxT => ?_
  change x ∈ threeRetainedRanks at hxU
  rw [threeRetainedRanks, mem_biUnion] at hxU
  obtain ⟨r, hr, hx⟩ := hxU
  have hne : r ≠ d := by
    simp only [mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl | rfl
    · exact Ne.symm h3
    · exact Ne.symm h6
    · exact Ne.symm h7
  have hxF : x ∈ (spanning d k).image (hclass d k) := mem_coe.mp hxT.1
  exact disjoint_left.mp (spanning_images_disjoint (k := 8 - r) (k' := k) hne)
    (spanningWithoutBadClasses_subset_spanning _ _ hx) hxF

private theorem retained_four_five_disjoint : Disjoint retainedRankFour retainedRankFive := by
  classical
  refine Set.disjoint_left.mpr fun x hx₄ hx₅ => ?_
  change x ∈ rankFourClasses ∧ x ∈ outsideDoubleClasses 8 at hx₄
  change x ∈ rankFiveClasses ∧ x ∈ outsideDoubleClasses 8 at hx₅
  exact disjoint_left.mp
    (spanning_images_disjoint (d := 4) (k := 4) (d' := 5) (k' := 3) (by decide)) hx₄.1 hx₅.1

private theorem retained_two_count_le_gap :
    #threeRetainedRanks + retainedRankFour.ncard + retainedRankFive.ncard ≤ g 256 - g 128 := by
  have h₄ : retainedRankFour ⊆ outsideDoubleClasses 8 := Set.inter_subset_right
  have h₅ : retainedRankFive ⊆ outsideDoubleClasses 8 := Set.inter_subset_right
  have hd₄ : Disjoint (↑threeRetainedRanks : Set _) retainedRankFour :=
    three_retained_ranks_disjoint (d := 4) (k := 4) (by decide) (by decide) (by decide)
  have hd₅ : Disjoint (↑threeRetainedRanks : Set _) retainedRankFive :=
    three_retained_ranks_disjoint (d := 5) (k := 3) (by decide) (by decide) (by decide)
  have hd : Disjoint ((↑threeRetainedRanks : Set _) ∪ retainedRankFour) retainedRankFive :=
    disjoint_sup_left.mpr ⟨hd₅, retained_four_five_disjoint⟩
  have htotal := Set.ncard_le_ncard
    (Set.union_subset (Set.union_subset three_retained_ranks_subset h₄) h₅)
    (outsideDoubleClasses_finite 8)
  rw [Set.ncard_union_eq hd (threeRetainedRanks.finite_toSet.union retained_rank_four_finite)
    retained_rank_five_finite, Set.ncard_union_eq hd₄ threeRetainedRanks.finite_toSet
    retained_rank_four_finite, Set.ncard_coe_finset, ncard_outsideDoubleClasses 8 (by decide)] at htotal
  exact htotal

private theorem add_two_rank_bounds {a b c e f u : ℕ} (ha : 25527 ≤ a + b)
    (hc : 3308 ≤ c + e) (hf : 38 ≤ f) (hu : f + c + a ≤ u) :
    28873 - (b + e) ≤ u := by
  omega

open Classical in
/-- Caps on both doubled Higman families strengthen the order-256 gap. -/
theorem order256_gap_lower_of_two_order128_higman_caps {B C : ℕ}
    (hB : #((spanning 4 3).image (hclass 4 3)) ≤ B)
    (hC : #((spanning 3 4).image (hclass 3 4)) ≤ C) :
    28873 - (B + C) ≤ g 256 - g 128 :=
  add_two_rank_bounds (retained_rank_five_count hB) (retained_rank_four_count hC)
    three_retained_ranks_count retained_two_count_le_gap

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.order256_gap_lower_of_two_order128_higman_caps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.order256_gap_lower_of_two_order128_higman_caps
