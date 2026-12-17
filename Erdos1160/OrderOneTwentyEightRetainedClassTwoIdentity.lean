module

public import Erdos1160.HigmanDisjointCount

@[expose] public section

set_option autoImplicit false

open Finset CategoryTheory

namespace Erdos1160.Higman

open Classical in
private theorem retained_image_lower (d k B : ℕ) (hk : k ≤ d * (d + 1) / 2)
    (h : glCard d * glCard k * (B - 1) + (2 ^ d - 1) * 2 ^ (k * (d * (d + 1) / 2 - d)) <
      ∏ i : Fin k, (2 ^ (d * (d + 1) / 2) - 2 ^ i.val)) :
    B ≤ #((spanningWithoutBadQuadraticDirection d k).image (hclass d k)) := by
  let S := spanning d k
  let T := spanningWithoutBadQuadraticDirection d k
  let U := (univ : Finset (Idx d → Fin k → ZMod 2)).filter
    fun b => ∃ v : Fin d → ZMod 2, v ≠ 0 ∧ BadQuadraticDirection b v
  have hTS : T ⊆ S := filter_subset _ _
  have hbad : S \ T ⊆ U := by
    intro b hb
    unfold S T at hb
    obtain ⟨hs, ht⟩ := mem_sdiff.mp hb
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    by_contra hg
    exact ht (mem_filter.mpr ⟨hs, by simpa only [BadQuadraticDirection] using hg⟩)
  have hfib : #T ≤ glCard d * glCard k * #(T.image (hclass d k)) := by
    refine card_le_mul_card_image (f := hclass d k) _ _ fun x hx => ?_
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
    exact (card_le_card (filter_subset_filter _ hTS)).trans (card_fiber_le d k b (hTS hb))
  have hcount : (∏ i : Fin k, (2 ^ (d * (d + 1) / 2) - 2 ^ i.val)) ≤
      glCard d * glCard k * #(T.image (hclass d k)) +
        (2 ^ d - 1) * 2 ^ (k * (d * (d + 1) / 2 - d)) := by
    have hsplit : #(S \ T) + #T = #S := card_sdiff_add_card_eq_card hTS
    rw [← card_spanning_eq_prod d k hk]
    change #S ≤ _
    rw [← hsplit, add_comm]
    exact Nat.add_le_add hfib ((card_le_card hbad).trans (card_bad_quadratic_families_le d k))
  change B ≤ #(T.image (hclass d k))
  by_contra! hB
  exact (not_lt_of_ge (hcount.trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (by omega)) _))) h

/-- At least 337 order-128 classes with central elementary squares are outside the doubled
image, using only the identity terms in their coordinate counts. -/
theorem three_hundred_thirty_seven_le_order_one_twenty_eight_retained_class_two :
    337 ≤ (classesWith (fun G : FiniteGrp.{0} => HasCentralElementarySquares G) 128 \
      (doubleClass '' (cls '' {G : FiniteGrp.{0} | Nat.card G = 64}))).ncard := by
  classical
  let S (d : ℕ) := (spanningWithoutBadQuadraticDirection d (7 - d)).image (hclass d (7 - d))
  let U := (range 8).biUnion S
  have hU : (↑U : Set _) ⊆
      classesWith (fun G : FiniteGrp.{0} => HasCentralElementarySquares G) 128 \
        (doubleClass '' (cls '' {G : FiniteGrp.{0} | Nat.card G = 64})) := by
    change (↑((range 8).biUnion S) : Set (Quotient (isIsomorphicSetoid FiniteGrp.{0}))) ⊆ _
    rw [Finset.coe_biUnion]
    refine Set.iUnion₂_subset fun d hd => ?_
    intro x hx
    have hd' := mem_range.mp (mem_coe.mp hd)
    change x ∈ (spanningWithoutBadQuadraticDirection d (7 - d)).image (hclass d (7 - d)) at hx
    obtain ⟨b, hb, hbx⟩ := mem_image.mp hx
    obtain ⟨hs, hg⟩ := mem_filter.mp hb
    have hsp : Spans b := by simpa [spanning] using hs
    have horder : Nat.card (HG b) = 128 := by
      rw [card_HG, Nat.add_sub_of_le (by omega : d ≤ 7)]
      rfl
    refine ⟨⟨FiniteGrp.of (HG b), ⟨horder, hasCentralElementarySquares_HG b⟩, hbx⟩, ?_⟩
    rintro ⟨_, ⟨G, -, rfl⟩, heq⟩
    have he := heq.trans hbx.symm
    rw [doubleClass_cls, hclass, cls_eq_iff] at he
    exact hg (exists_bad_quadratic_direction_of_double hsp he.some)
  have hdisj : (↑(range 8) : Set ℕ).PairwiseDisjoint S := by
    intro d hd d' hd' hne
    apply disjoint_left.mpr
    intro x hx hx'
    obtain ⟨b, hb, he⟩ := mem_image.mp hx
    obtain ⟨b', hb', he'⟩ := mem_image.mp hx'
    have hs : Spans b := by simpa [spanning] using (mem_filter.mp hb).1
    have hs' : Spans b' := by simpa [spanning] using (mem_filter.mp hb').1
    obtain ⟨e⟩ : Nonempty (HG b ≃* HG b') :=
      (cls_eq_iff _ _).mp (he.trans he'.symm)
    exact hne (higman_dimensions_eq hs hs' e).1
  let lower (d : ℕ) := if d = 3 then 4 else if d = 4 then 314 else if d = 5 then 18
    else if d = 6 then 1 else 0
  have hlow (d : ℕ) (hd : d ∈ range 8) : lower d ≤ (S d).card := by
    have hd' := mem_range.mp hd
    interval_cases d
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact retained_image_lower 3 4 4 (by decide) (by decide +kernel)
    · exact retained_image_lower 4 3 314 (by decide) (by decide +kernel)
    · exact retained_image_lower 5 2 18 (by decide) (by decide +kernel)
    · exact retained_image_lower 6 1 1 (by decide) (by decide +kernel)
    · exact Nat.zero_le _
  have hsum : 337 ≤ U.card := by
    have h := sum_le_sum hlow
    rw [← card_biUnion hdisj] at h
    have hl : ∑ d ∈ range 8, lower d = 337 := by decide +kernel
    exact hl ▸ h
  exact hsum.trans (by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hU
      ((classesWith_finite (fun G : FiniteGrp.{0} => HasCentralElementarySquares G) 128).sdiff))

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.three_hundred_thirty_seven_le_order_one_twenty_eight_retained_class_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.three_hundred_thirty_seven_le_order_one_twenty_eight_retained_class_two
