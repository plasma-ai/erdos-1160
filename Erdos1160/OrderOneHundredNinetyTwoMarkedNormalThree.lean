module

public import Erdos1160.OrderSixtyFourRankTwoMarkedCount
public import Erdos1160.OrderSixtyFourRankThreeMarkedCheckComplete
public import Erdos1160.OrderSixtyFourRankFourMarkedCheckComplete
import all Erdos1160.OrderSixtyFourDeduplicatedRanks
import Erdos1160.OrderSixtyFourRankTwoDeduplicated
import Mathlib.Data.Fin.VecNotation

/-!
# Counting the normal Sylow-three family at order 192 by marked complements
-/

@[expose] public section

open CategoryTheory Finset

namespace Erdos1160

private abbrev RankThree :=
  OrderSixtyFourMarkedRoot.MarkedIndex order64RankThreeMarkedChart order64RankThreeMarkedRow

private abbrev RankFour :=
  OrderSixtyFourMarkedRoot.MarkedIndex order64RankFourMarkedChart order64RankFourMarkedRow

private abbrev Index := OrderSixtyFourRankTwoMarkedIndex ⊕ RankThree ⊕ RankFour

private noncomputable def model : Index → FiniteGrp.{0}
  | .inl i => OrderSixtyFourMarkedRoot.markedModel i
  | .inr (.inl i) => OrderSixtyFourMarkedRoot.markedModel i
  | .inr (.inr i) => OrderSixtyFourMarkedRoot.markedModel i

private noncomputable def character : (i : Index) → model i →* CentralTwo
  | .inl i => OrderSixtyFourMarkedRoot.markedCharacter i
  | .inr (.inl i) => OrderSixtyFourMarkedRoot.markedCharacter i
  | .inr (.inr i) => OrderSixtyFourMarkedRoot.markedCharacter i

private theorem index_card_le : Nat.card Index ≤ 1869 := by
  have h₂ := OrderSixtyFourMarkedRoot.markedIndex_card_le
    order64RankTwoMarkedChart order64RankTwoMarkedRow
  have h₃ := OrderSixtyFourMarkedRoot.markedIndex_card_le
    order64RankThreeMarkedChart order64RankThreeMarkedRow
  have h₄ := OrderSixtyFourMarkedRoot.markedIndex_card_le
    order64RankFourMarkedChart order64RankFourMarkedRow
  rw [order64RankTwoMarkedretained_card] at h₂
  rw [order64RankThreeMarkedretained_card] at h₃
  rw [order64RankFourMarkedretained_card] at h₄
  dsimp [Index, RankThree, RankFour, OrderSixtyFourRankTwoMarkedIndex]
  rw [Nat.card_sum, Nat.card_sum]
  omega

private theorem rank_three_cover {G : Type} [Group G] [Finite G]
    (hG : Nat.card G = 64) (hR : Group.rank G = 3) (χ : G →* CentralTwo) :
    ∃ i : RankThree, ∃ e : G ≃* OrderSixtyFourMarkedRoot.markedModel i,
      ∀ x, OrderSixtyFourMarkedRoot.markedCharacter i (e x) = χ x :=
  OrderSixtyFourMarkedRoot.marked_cover (by decide) _ _ _
    order64_rank_three_root_isom_source_cover checkedRankThreeRootMaps
    _ order64RankThreeMarkedchecked hG hR χ

private theorem rank_four_cover {G : Type} [Group G] [Finite G]
    (hG : Nat.card G = 64) (hR : Group.rank G = 4) (χ : G →* CentralTwo) :
    ∃ i : RankFour, ∃ e : G ≃* OrderSixtyFourMarkedRoot.markedModel i,
      ∀ x, OrderSixtyFourMarkedRoot.markedCharacter i (e x) = χ x :=
  OrderSixtyFourMarkedRoot.marked_cover (by decide) _ _ _
    order64_rank_four_root_isom_source_cover checkedRankFourRootMaps
    _ order64RankFourMarkedchecked hG hR χ

/-- The marked complements give at most 2,159 groups of order 192 with normal Sylow three. -/
theorem normal_three_one_hundred_ninety_two_classes_le_2159 : gWith HasNormalThree 192 ≤ 2159 := by
  let R : Finset (Fin 7) := {2, 3, 4}
  have h := normal_three_two_power_classes_le_marked_add_sum_rank 6 R model character
    (by
      intro G _ _ hG χ d hd hr
      have hd' : d = 2 ∨ d = 3 ∨ d = 4 := by simpa only [R, mem_insert, mem_singleton] using hd
      rcases hd' with h₂ | h₃ | h₄
      · obtain ⟨i, e, he⟩ := order_sixty_four_rank_two_marked_cover hG
          (hr.trans ((congrArg Fin.val h₂).trans (by decide))) χ
        exact ⟨Sum.inl i, e, he⟩
      · obtain ⟨i, e, he⟩ := rank_three_cover hG (hr.trans ((congrArg Fin.val h₃).trans (by decide))) χ
        exact ⟨Sum.inr (Sum.inl i), e, he⟩
      · obtain ⟨i, e, he⟩ := rank_four_cover hG (hr.trans ((congrArg Fin.val h₄).trans (by decide))) χ
        exact ⟨Sum.inr (Sum.inr i), e, he⟩)
  let caps : Fin 7 → ℕ := ![0, 1, 53, 137, 68, 7, 1]
  calc
    _ ≤ Nat.card Index + ∑ d ∈ univ.filter (fun d => d ∉ R), 2 ^ d.val * orderSixtyFourRankCount d := h
    _ ≤ 1869 + ∑ d ∈ univ.filter (fun d => d ∉ R), 2 ^ d.val * caps d :=
      Nat.add_le_add index_card_le
        (sum_le_sum fun d _ => Nat.mul_le_mul_left _ (order_sixty_four_deduplicated_rank_bounds d))
    _ = 2159 := by decide +kernel

end Erdos1160

/-- info: 'Erdos1160.normal_three_one_hundred_ninety_two_classes_le_2159' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_three_one_hundred_ninety_two_classes_le_2159
