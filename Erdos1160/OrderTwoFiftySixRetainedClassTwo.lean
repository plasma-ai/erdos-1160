module

public import Erdos1160.HigmanDisjointCount
import all Erdos1160.OrderOneTwentyEightRetainedClassTwoIdentity

/-!
# Retained Higman families of order 256
-/

@[expose] public section

open Finset CategoryTheory

namespace Erdos1160.Higman

/-- The retained Higman families in five distinct generator ranks give at
least 23,625 groups of order 256 outside the doubling image. -/
theorem order_two_fifty_six_retained_higman_le_dyadic_gap :
    23625 ≤ g 256 - g 128 := by
  classical
  let S (d : ℕ) := (spanningWithoutBadQuadraticDirection d (8 - d)).image (hclass d (8 - d))
  let U := (range 9).biUnion S
  let P := cls '' {G : FiniteGrp.{0} | Nat.card G = 128}
  let Q := cls '' {G : FiniteGrp.{0} | Nat.card G = 256}
  let W := doubleClass '' P
  have hWQ : W ⊆ Q := by
    rintro z ⟨y, hy, rfl⟩
    simpa only [show 2 * 128 = 256 by decide] using doubleClass_mapsTo 128 hy
  have hU : (↑U : Set _) ⊆ Q \ W := by
    change (↑((range 9).biUnion S) : Set (Quotient (isIsomorphicSetoid FiniteGrp.{0}))) ⊆ _
    rw [Finset.coe_biUnion]
    refine Set.iUnion₂_subset fun d hd => ?_
    intro x hx
    have hd' := mem_range.mp (mem_coe.mp hd)
    change x ∈ (spanningWithoutBadQuadraticDirection d (8 - d)).image (hclass d (8 - d)) at hx
    obtain ⟨b, hb, hbx⟩ := mem_image.mp hx
    obtain ⟨hs, hg⟩ := mem_filter.mp hb
    have hsp : Spans b := by simpa [spanning] using hs
    have horder : Nat.card (HG b) = 256 := by
      rw [card_HG, Nat.add_sub_of_le (by omega : d ≤ 8)]
      rfl
    refine ⟨⟨FiniteGrp.of (HG b), horder, hbx⟩, ?_⟩
    rintro ⟨_, ⟨G, -, rfl⟩, heq⟩
    have he := heq.trans hbx.symm
    rw [doubleClass_cls, hclass, cls_eq_iff] at he
    exact hg (exists_bad_quadratic_direction_of_double hsp he.some)
  have hdisj : (↑(range 9) : Set ℕ).PairwiseDisjoint S := by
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
  let lower (d : ℕ) := if d = 3 then 1 else if d = 4 then 2666 else if d = 5 then 20921
    else if d = 6 then 36 else if d = 7 then 1 else 0
  have hlow (d : ℕ) (hd : d ∈ range 9) : lower d ≤ (S d).card := by
    have hd' := mem_range.mp hd
    interval_cases d
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact retained_image_lower 3 5 1 (by decide) (by decide +kernel)
    · exact retained_image_lower 4 4 2666 (by decide) (by decide +kernel)
    · exact retained_image_lower 5 3 20921 (by decide) (by decide +kernel)
    · exact retained_image_lower 6 2 36 (by decide) (by decide +kernel)
    · exact retained_image_lower 7 1 1 (by decide) (by decide +kernel)
    · exact Nat.zero_le _
  have hsum : 23625 ≤ U.card := by
    have h := sum_le_sum hlow
    rw [← card_biUnion hdisj] at h
    have hl : ∑ d ∈ range 9, lower d = 23625 := by decide +kernel
    exact hl ▸ h
  have hQfin : Q.Finite := classes_finite _
  have hdiff : (Q \ W).ncard = g 256 - g 128 := by
    rw [Set.ncard_sdiff' hWQ hQfin]
    change Q.ncard - (doubleClass '' P).ncard = _
    rw [(doubleClass_injOn 128).ncard_image]
    rfl
  rw [← hdiff]
  exact hsum.trans (by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hU hQfin.sdiff)

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.order_two_fifty_six_retained_higman_le_dyadic_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.order_two_fifty_six_retained_higman_le_dyadic_gap
