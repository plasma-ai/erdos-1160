module

public import Erdos1160.OrderFiveHundredTwelveDisjointLower

public import Erdos1160.HigmanDoubledDimensions
public import Erdos1160.OrderTwoFiftySixBurnsideLower

import all Erdos1160.OrderFiveHundredTwelveDisjointLower

/-!
# The order-256 gap after counting rank-five Higman classes

The full Burnside count includes doubled classes. Their order-128
factors have first coordinate dimension four and second dimension three.
-/

@[expose] public section

open Finset CategoryTheory

namespace Erdos1160.Higman

open Classical in
private theorem spanning_images_disjoint {d k d' k' : ℕ} (h : d ≠ d') :
    Disjoint ((spanning d k).image (hclass d k))
      ((spanning d' k').image (hclass d' k')) := by
  classical
  refine disjoint_left.mpr fun x hx hx' => ?_
  obtain ⟨a, ha, he⟩ := mem_image.mp hx
  obtain ⟨b, hb, he'⟩ := mem_image.mp hx'
  have hs : Spans a := by simpa [spanning] using ha
  have hs' : Spans b := by simpa [spanning] using hb
  obtain ⟨e⟩ : Nonempty (HG a ≃* HG b) := (cls_eq_iff _ _).mp (he.trans he'.symm)
  exact h (higman_dimensions_eq hs hs' e).1

open Classical in
private theorem spanningWithoutBadClasses_subset_spanning (d k : ℕ) :
    spanningWithoutBadClasses d k ⊆ (spanning d k).image (hclass d k) := by
  classical
  exact image_subset_image (filter_subset _ _)

open Classical in
private theorem spanning_images_subset_order (d k : ℕ) :
    (↑((spanning d k).image (hclass d k)) : Set _) ⊆
      cls '' {G : FiniteGrp.{0} | Nat.card G = 2 ^ (d + k)} := by
  rintro x hx
  obtain ⟨b, hb, he⟩ := mem_image.mp (mem_coe.mp hx)
  exact ⟨FiniteGrp.of (HG b), card_HG b, he⟩


open Classical in
private theorem spanning_classes_inter_outsideDoubleClasses {d k m : ℕ} (hm : d + k = m) :
    (↑((spanning d k).image (hclass d k)) : Set _) ∩ outsideDoubleClasses m =
      (↑((spanning d k).image (hclass d k)) : Set _) \
        (doubleClass '' (cls '' {G : FiniteGrp.{0} | Nat.card G = 2 ^ (m - 1)})) := by
  have hP := spanning_images_subset_order d k
  rw [hm] at hP
  ext x
  simp only [outsideDoubleClasses, Set.mem_inter_iff, Set.mem_sdiff]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hP h.1, h.2⟩⟩

open Classical in
private noncomputable def rankFiveClasses : Finset (Quotient (isIsomorphicSetoid FiniteGrp.{0})) :=
  (spanning 5 3).image (hclass 5 3)

private def retainedRankFive : Set (Quotient (isIsomorphicSetoid FiniteGrp.{0})) :=
  (↑rankFiveClasses : Set _) ∩ outsideDoubleClasses 8

open Classical in
private noncomputable def otherRetainedRanks :
    Finset (Quotient (isIsomorphicSetoid FiniteGrp.{0})) :=
  ({3, 4, 6, 7} : Finset ℕ).biUnion (fun d => spanningWithoutBadClasses d (8 - d))

private theorem other_retained_rank {d : ℕ} (hd : d ∈ ({3, 4, 6, 7} : Finset ℕ)) :
    d + (8 - d) = 8 ∧ d ≠ 5 := by
  simp only [mem_insert, mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl <;> decide

private theorem other_retained_ranks_subset :
    (↑otherRetainedRanks : Set _) ⊆ outsideDoubleClasses 8 := by
  classical
  unfold otherRetainedRanks
  rw [coe_biUnion]
  refine Set.iUnion₂_subset (fun d hd => ?_)
  have h := spanningWithoutBadClasses_subset d (8 - d)
  rw [(other_retained_rank (mem_coe.mp hd)).1] at h
  exact h

private theorem retained_rank_five_finite : retainedRankFive.Finite :=
  rankFiveClasses.finite_toSet.inter_of_left _

private theorem add_bounds {a b c u : ℕ} (ha : 25527 ≤ a + b) (hc : 2704 ≤ c)
    (hu : c + a ≤ u) : 28231 - b ≤ u := by
  omega

private theorem count_after_exclusion {a b c e : ℕ} (hsplit : a + b = c) (ha : a ≤ e)
    (hc : 25527 ≤ c) : 25527 ≤ b + e := by
  omega

open Classical in
private theorem retained_rank_five_count {B : ℕ}
    (hB : #((spanning 4 3).image (hclass 4 3)) ≤ B) :
    25527 ≤ retainedRankFive.ncard + B := by
  let W := doubleClass '' (cls '' {G : FiniteGrp.{0} | Nat.card G = 128})
  have hdiff : retainedRankFive = (↑rankFiveClasses : Set _) \ W :=
    spanning_classes_inter_outsideDoubleClasses (d := 5) (k := 3) (m := 8) (by decide)
  have hsplit := Set.ncard_inter_add_ncard_sdiff_eq_ncard (↑rankFiveClasses : Set _) W
    rankFiveClasses.finite_toSet
  rw [← hdiff, Set.ncard_coe_finset] at hsplit
  have hcount : ((↑rankFiveClasses : Set _) ∩ W).ncard ≤ B :=
    (card_doubled_higman_classes_le 5 3 128).trans hB
  exact count_after_exclusion hsplit hcount order256_higman_five_three_classes_lower

private theorem other_retained_ranks_count : 2704 ≤ #otherRetainedRanks := by
  classical
  have hdisj : ((↑({3, 4, 6, 7} : Finset ℕ)) : Set ℕ).PairwiseDisjoint
      (fun d => spanningWithoutBadClasses d (8 - d)) := by
    intro d hd d' hd' hdd'
    exact (spanning_images_disjoint hdd').mono
      (spanningWithoutBadClasses_subset_spanning _ _) (spanningWithoutBadClasses_subset_spanning _ _)
  unfold otherRetainedRanks
  rw [card_biUnion hdisj, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_singleton]
  simp only [Nat.reduceSub]
  exact Nat.le_trans
    (show 2704 ≤ (0 + 1) + ((2665 + 1) + ((35 + 1) + (0 + 1))) by decide)
    (Nat.add_le_add (retained_higman_classes_lower 3 5 0 (by decide) (by decide +kernel))
      (Nat.add_le_add (retained_higman_classes_lower 4 4 2665 (by decide) (by decide +kernel))
        (Nat.add_le_add (retained_higman_classes_lower 6 2 35 (by decide) (by decide +kernel))
          (retained_higman_classes_lower 7 1 0 (by decide) (by decide +kernel)))))

set_option maxRecDepth 1024 in
private theorem other_retained_ranks_disjoint :
    Disjoint (↑otherRetainedRanks : Set _) retainedRankFive := by
  classical
  refine Set.disjoint_left.mpr fun x hxU hxT => ?_
  change x ∈ otherRetainedRanks at hxU
  rw [otherRetainedRanks, mem_biUnion] at hxU
  obtain ⟨d, hd, hx⟩ := hxU
  change x ∈ rankFiveClasses ∧ x ∈ outsideDoubleClasses 8 at hxT
  exact disjoint_left.mp
    (spanning_images_disjoint (d := d) (k := 8 - d) (d' := 5) (k' := 3)
      (other_retained_rank hd).2)
    (spanningWithoutBadClasses_subset_spanning _ _ hx) hxT.1

private theorem retained_count_le_gap :
    #otherRetainedRanks + retainedRankFive.ncard ≤ g 256 - g 128 := by
  have hT : retainedRankFive ⊆ outsideDoubleClasses 8 := Set.inter_subset_right
  have htotal := Set.ncard_le_ncard (Set.union_subset other_retained_ranks_subset hT)
    (outsideDoubleClasses_finite 8)
  rw [Set.ncard_union_eq other_retained_ranks_disjoint otherRetainedRanks.finite_toSet
    retained_rank_five_finite, Set.ncard_coe_finset, ncard_outsideDoubleClasses 8 (by decide)] at htotal
  exact htotal

open Classical in
/-- A cap on the doubled rank-five classes improves the combined dyadic gap. -/
theorem order256_gap_lower_of_order128_higman_four_three_cap {B : ℕ}
    (hB : #((spanning 4 3).image (hclass 4 3)) ≤ B) :
    28231 - B ≤ g 256 - g 128 :=
  add_bounds (retained_rank_five_count hB) other_retained_ranks_count retained_count_le_gap

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.order256_gap_lower_of_order128_higman_four_three_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.order256_gap_lower_of_order128_higman_four_three_cap
