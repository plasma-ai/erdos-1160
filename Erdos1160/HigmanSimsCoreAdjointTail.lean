module

public import Erdos1160.HigmanSimsCoreAdjointOne
public import Erdos1160.HigmanSimsBinaryOrdinaryChain
public import Erdos1160.HigmanSimsOrderedMixedWindow
public import Erdos1160.HigmanSimsRawBreadthDepth
import all Erdos1160.HigmanSimsRawBreadthDepth
import all Erdos1160.HigmanSimsCommonFirstDepth

/-!
# Breadth cost of the first nontrivial higher layers
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman.SimsOuterProfile.Witness

variable {m d c : ℕ} {P : SimsOuterProfile m d c} {G : Type}
  [Group G] [Finite G] [Group.IsNilpotent G] (W : P.Witness G)

omit [Group.IsNilpotent G] in
include W in
private theorem breadth_le_height {i : ℕ} (hi : 0 < i) : P.breadth i ≤ P.height i := by
  have h := (P.sites.breadth_spec W.chart.actual hi).1
  rw [W.breadth i hi, W.radix] at h
  exact h

include W in
/-- A binary chart with two or more third marks pays one further breadth bit
in addition to the credit at every occupied successor. -/
theorem occupiedSuccessors_lt_breadth_of_two_le_third (hc : 3 ≤ c)
    (h₁ : ∀ j, P.radixExponent 1 j = 1) (ht : 2 ≤ P.height 3) :
    P.occupiedSuccessors < P.totalBreadth := by
  have h₂ : 2 ≤ P.breadth 2 := by
    by_contra! h
    have := W.third_height_le_one_of_second_breadth h₁ (by omega)
    omega
  unfold SimsOuterProfile.occupiedSuccessors SimsOuterProfile.totalBreadth
  apply Finset.sum_lt_sum
  · intro i hi
    split
    · rename_i h
      have hs := W.successor_le_breadth hi
      by_contra! he
      have hz : P.breadth i = 0 := by omega
      simp only [hz, mul_zero] at hs
      omega
    · exact Nat.zero_le _
  · refine ⟨2, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, ?_⟩
    change (if 0 < P.height 3 then 1 else 0) < P.breadth 2
    rw [ite_eq_left (lt_of_lt_of_le (by decide : 0 < 2) ht)]
    omega

include W in
/-- Under binary first radices, total breadth at most one leaves at most a
single bit above weight two. -/
theorem higherHeight_le_one_of_totalBreadth (hc : 3 ≤ c)
    (h₁ : ∀ j, P.radixExponent 1 j = 1) (hb : P.totalBreadth ≤ 1) :
    m - d - P.layout.layerSize 2 ≤ 1 := by
  classical
  have h₂ := W.second_radix_one_of_binaryFirst h₁
  have hB : P.breadth 2 + (∑ i ∈ Finset.Ico 3 c, P.breadth i) = P.totalBreadth := by
    exact (Finset.sum_eq_sum_Ico_succ_bot (by omega : 2 < c) P.breadth).symm
  have ht := W.third_height_le_one_of_second_breadth h₁ (by omega)
  have htail : ∀ i, 3 ≤ i → i ≤ c → P.height 3 = 0 → P.height i = 0 := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact fun _ h => h
    | succ i hi ih =>
      intro hic hz
      have hs := W.successor_le_breadth (i := i) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      have he := W.breadth_le_height (i := i) (by omega)
      have he' := ih (by omega) hz
      have h0 : P.breadth i = 0 := by omega
      simpa only [h0, mul_zero, Nat.le_zero] using hs
  rw [← P.sum_height_ge_three h₁ h₂]
  by_cases hz : P.height 3 = 0
  · have he : (∑ i ∈ Finset.Icc 3 c, P.height i) = 0 := by
      apply Finset.sum_eq_zero
      exact fun i hi => htail i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2 hz
    omega
  have h₂pos : 0 < P.breadth 2 := by
    have hs := W.successor_le_breadth (i := 2) (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
    by_contra! he
    have h0 : P.breadth 2 = 0 := by omega
    simp only [h0, mul_zero] at hs
    exact hz (Nat.eq_zero_of_le_zero (show P.height 3 ≤ 0 from hs))
  have hs := Finset.sum_le_sum (fun i (hi : i ∈ Finset.Ico 3 c) =>
    W.successor_le_breadth (i := i) (Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp hi).1; omega,
      (Finset.mem_Ico.mp hi).2⟩))
  have hzero : (∑ i ∈ Finset.Ico 3 c, P.breadth i) = 0 := by omega
  rw [← Finset.mul_sum, hzero, mul_zero, Finset.sum_Ico_add'] at hs
  rw [split_heights hc]
  simp only [Nat.reduceAdd, Finset.Ico_add_one_right_eq_Icc] at hs
  simp only [Nat.reduceAdd]
  omega

/-- Binary charts still in the original middle-rank remainder pay total
breadth at least two, independently of the exponent and cutoff above two. -/
theorem two_le_totalBreadth_of_middleRank {G : FiniteGrp.{0}} [Group.IsNilpotent G]
    (W : P.Witness G) (hcard : Nat.card G = 2^m) (hc : 3 ≤ c)
    (h₁ : ∀ j, P.radixExponent 1 j = 1) (hG : NonabelianMiddleRankFamily m G) :
    2 ≤ P.totalBreadth := by
  by_contra! h
  have := W.higherHeight_le_one_of_totalBreadth hc h₁ (by omega)
  have := W.three_le_higherHeight_of_middleRank hcard hc h₁ hG
  omega

/-- A surviving near-critical profile has breadth two through four and
bounded higher height. -/
theorem nearCritical_bounds_of_orderedMixed_remainder {G : FiniteGrp.{0}} [Group.IsNilpotent G]
    (W : P.Witness G) (S : SimsPrescribedFirstSecond G) (hcore : P.coreSize = S.flag.length)
    (hcard : Nat.card G = 2 ^ m) (hc : 3 ≤ c) (hcm : c ≤ m)
    (h₁ : ∀ j, P.radixExponent 1 j = 1) (hz : 1048576 ≤ m - d)
    (hlo : 199 * (m - d) ≤ 100 * d) (hhi : 10 * d ≤ 21 * (m - d))
    (hG : NonabelianMiddleRankFamily m G)
    (hrest : ¬ (HasSimsOrderedMixedProfile m G ∨ HasSimsRawBreadthPairs m G ∨
      HasSimsVariableWedgeLeastCoreProfile m G)) :
    2 ≤ P.totalBreadth ∧ P.totalBreadth ≤ 4 ∧
      3 ≤ m - d - P.layout.layerSize 2 ∧
      (m - d - P.layout.layerSize 2) ^ 2 ≤ 48 * (m - d) := by
  refine ⟨W.two_le_totalBreadth_of_middleRank hcard hc h₁ hG, ?_,
    W.three_le_higherHeight_of_middleRank hcard hc h₁ hG, ?_⟩
  · by_contra! hb
    exact hrest (simsOrderedMixed_or_binaryFamilies_of_height W S hcore hc hcm h₁ hz
      (by omega) hhi (Or.inr (Or.inr ⟨hlo, Or.inl hb⟩)))
  · by_contra! hh
    exact hrest (simsOrderedMixed_or_binaryFamilies_of_height W S hcore hc hcm h₁ hz
      (by omega) hhi (Or.inr (Or.inr ⟨hlo, Or.inr hh⟩)))

end Erdos1160.Higman.SimsOuterProfile.Witness

/--
info: 'Erdos1160.Higman.SimsOuterProfile.Witness.two_le_totalBreadth_of_middleRank' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.SimsOuterProfile.Witness.two_le_totalBreadth_of_middleRank

/--
info: 'Erdos1160.Higman.SimsOuterProfile.Witness.nearCritical_bounds_of_orderedMixed_remainder' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.SimsOuterProfile.Witness.nearCritical_bounds_of_orderedMixed_remainder
