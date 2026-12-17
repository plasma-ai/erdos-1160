module

public import Erdos1160.OrderOneHundredSixtyActionCover
public import Erdos1160.OrderOneHundredSixtySplitCount

/-!
# Counting the order-160 split family

There are at most fourteen kernel classes, two quotient classes and eighty
actions per fixed pair, after conjugating the order-five image.
-/

@[expose] public section

namespace Erdos1160

/-- At most 2240 classes of order 160 occur in the split family with nontrivial
order-five action. -/
theorem order_one_hundred_sixty_nontrivial_five_split_classes_le :
    gWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 16 ∧
      HasNontrivialOrderFiveSplit N E) 160 ≤ 2240 := by
  exact gWith_nontrivial_order_five_split_le_of_budget 80 fun N H hN hH =>
    exists_nontrivial_order_five_action_cover (N := N) (H := H) hN hH

end Erdos1160

/-- info: 'Erdos1160.order_one_hundred_sixty_nontrivial_five_split_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order_one_hundred_sixty_nontrivial_five_split_classes_le
