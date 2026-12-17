module

public import Erdos1160.OrderSixtyFourRankTwoMarkedCheckComplete
public import Erdos1160.NormalThreeRankRefinedCover
import all Erdos1160.OrderSixtyFourRankTwoDeduplicated
import all Erdos1160.OrderSixtyFourRootIsomCoverage
import Mathlib.Data.Fin.VecNotation

/-!
# The marked rank-two order-64 cover
-/

@[expose] public section

open CategoryTheory Finset

namespace Erdos1160

/-- Actual marked rank-two roots among the retained code pairs. -/
abbrev OrderSixtyFourRankTwoMarkedIndex :=
  OrderSixtyFourMarkedRoot.MarkedIndex order64RankTwoMarkedChart order64RankTwoMarkedRow

/-- Every marked rank-two group of order 64 is represented by a retained pair. -/
theorem order_sixty_four_rank_two_marked_cover
    {G : Type} [Group G] [Finite G] (hG : Nat.card G = 64) (hr : Group.rank G = 2)
    (χ : G →* CentralTwo) :
    ∃ i : OrderSixtyFourRankTwoMarkedIndex, ∃ e : G ≃* OrderSixtyFourMarkedRoot.markedModel i,
      ∀ x, OrderSixtyFourMarkedRoot.markedCharacter i (e x) = χ x :=
  OrderSixtyFourMarkedRoot.marked_cover (by decide) _ _ _
    (order64_root_isom_source_cover _ order64RankTwoRootSourceIndices)
    checkedRankTwoRootMaps _ order64RankTwoMarkedchecked hG hr χ

/-- The rank-two marked cover reduces the normal Sylow-three count to 2,651. -/
theorem normal_three_one_hundred_ninety_two_classes_le_2651 : gWith HasNormalThree 192 ≤ 2651 := by
  let R : Finset (Fin 7) := {2}
  have h := normal_three_two_power_classes_le_marked_add_sum_rank (I := OrderSixtyFourRankTwoMarkedIndex)
    6 R OrderSixtyFourMarkedRoot.markedModel OrderSixtyFourMarkedRoot.markedCharacter
    (by
      intro G _ _ hG χ d hd hr
      have h₂ : d = 2 := mem_singleton.mp hd
      exact order_sixty_four_rank_two_marked_cover hG (hr.trans ((congrArg Fin.val h₂).trans (by decide))) χ)
  have hpair := OrderSixtyFourMarkedRoot.markedIndex_card_le
    order64RankTwoMarkedChart order64RankTwoMarkedRow
  rw [order64RankTwoMarkedretained_card] at hpair
  let caps : Fin 7 → ℕ := ![0, 1, 53, 137, 68, 7, 1]
  calc
    _ ≤ Nat.card OrderSixtyFourRankTwoMarkedIndex +
        ∑ d ∈ univ.filter (fun d => d ∉ R), 2 ^ d.val * orderSixtyFourRankCount d := h
    _ ≤ 177 + ∑ d ∈ univ.filter (fun d => d ∉ R), 2 ^ d.val * caps d :=
      Nat.add_le_add hpair
        (sum_le_sum fun d _ => Nat.mul_le_mul_left _ (order_sixty_four_deduplicated_rank_bounds d))
    _ = 2651 := by decide +kernel

end Erdos1160

/-- info: 'Erdos1160.normal_three_one_hundred_ninety_two_classes_le_2651' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_three_one_hundred_ninety_two_classes_le_2651
