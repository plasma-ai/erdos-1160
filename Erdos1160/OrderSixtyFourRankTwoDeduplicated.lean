module

public import Erdos1160.OrderSixtyFourCount
public import Erdos1160.OrderSixtyFourRankTwoRootIsoCheckComplete

import all Erdos1160.OrderSixtyFourDeduplicatedRanks
import all Erdos1160.OrderSixtyFourRootIsomCoverage
import Erdos1160.OrderSixtyFourRankFiveCount
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Deduplicating the rank-two classes at order 64
-/

@[expose] public section

open CategoryTheory Finset

namespace Erdos1160

private def order128RankTwoRepresentative (j : Fin 53) : Order128RootChart :=
  order128Certificate order64RankTwoRepresentativeIndices[j.val]!

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem order64RankTwoRootSourceIndices :
    order64RankTwoRootIsomData.toList.map Prod.fst =
      (List.finRange 1060).filter
        (fun j => order64ChartRank (order128Certificate j).parentIndex == 2) := by
  decide +kernel

set_option maxRecDepth 16000 in
private theorem checkedRankTwoRootMaps :
    Order128RootMapsChecked order128RankTwoRepresentative
      order64RankTwoRootIsomData order64RankTwoRootInverseData := by
  intro r
  have hlen : order64RankTwoRootIsomData.size = 205 := by decide +kernel
  let r' : Fin 205 := ⟨r.val, by rw [← hlen]; exact r.isLt⟩
  let row := order64RankTwoRootIsomData[r.val]
  have hentry : order64RankTwoRootIsomData[r'.val]! = row :=
    getElem!_pos order64RankTwoRootIsomData r.val r.isLt
  have hmaps : row.1 = order64RankTwoRepresentativeIndices[row.2.1.val]! ∨
      (order128Certificate row.1).RootIsoCheck (order128RankTwoRepresentative row.2.1)
        row.2.2 order64RankTwoRootInverseData[r.val]! := by
    simpa only [order64RankTwoRootIsoSource, order64RankTwoRootIsoTarget,
      order64RankTwoRootIsoChecked, order128RankTwoRepresentative, hentry, r'] using
      order64RankTwoRootIsochecked_or_same r'
  exact hmaps.imp (congrArg order128Certificate) id

/-- At most 53 rank-two isomorphism classes occur at order 64. -/
theorem g_sixty_four_rank_two_le_fifty_three :
    gWith (fun G : FiniteGrp.{0} => Group.rank G = 2) 64 ≤ 53 :=
  order_sixty_four_rank_le_root_representative_count (by decide) _ _ _
    (order64_root_isom_source_cover _ order64RankTwoRootSourceIndices) checkedRankTwoRootMaps

/-- The rank caps from the deduplicated root covers. -/
theorem order_sixty_four_deduplicated_rank_bounds (d : Fin 7) :
    orderSixtyFourRankCount d ≤ (![0, 1, 53, 137, 68, 7, 1] : Fin 7 → ℕ) d := by
  obtain ⟨h3, h4⟩ := order_sixty_four_deduplicated_rank_caps
  fin_cases d
  · exact order_sixty_four_rank_zero_eq_zero.le
  · exact order_sixty_four_rank_one_le_one
  · exact g_sixty_four_rank_two_le_fifty_three
  · exact h3
  · exact h4
  · exact g_sixty_four_rank_five_le_seven
  · exact order_sixty_four_rank_six_le_one

/-- The deduplicated ranks give at most 267 isomorphism classes at order 64. -/
theorem g_sixty_four_le_267 : g 64 ≤ 267 := by
  let caps : Fin 7 → ℕ := ![0, 1, 53, 137, 68, 7, 1]
  calc
    g 64 ≤ ∑ d : Fin 7, orderSixtyFourRankCount d := g_two_pow_le_sum_rank 6
    _ ≤ ∑ d : Fin 7, caps d :=
      sum_le_sum fun d _ => order_sixty_four_deduplicated_rank_bounds d
    _ = 267 := by decide +kernel

end Erdos1160

/-- info: 'Erdos1160.g_sixty_four_rank_two_le_fifty_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_sixty_four_rank_two_le_fifty_three

/-- info: 'Erdos1160.g_sixty_four_le_267' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_sixty_four_le_267
