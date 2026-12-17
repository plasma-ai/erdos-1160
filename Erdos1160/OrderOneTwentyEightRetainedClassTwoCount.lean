module

public import Erdos1160.OrderOneTwentyEightCycleThreeLower
public import Erdos1160.OrderOneTwentyEightRetainedClassTwo
public import Erdos1160.OrderOneTwentyEightSixOneLower
public import Erdos1160.OrderOneTwentyEightThreeFourLower
public import Erdos1160.OrderSixtyFourHigmanPlaneCount
public import Erdos1160.OrderSixtyFourHigmanThreeThree
public import Erdos1160.QuadraticSwapFiveCodimTwo

@[expose] public section

set_option autoImplicit false

open CategoryTheory

namespace Erdos1160.Higman

/-- At least 583 classes at order 128 have central elementary squares and lie
outside the image of adjoining a direct factor of order two. -/
theorem five_hundred_eighty_three_le_order_one_twenty_eight_retained_class_two :
    583 ≤ (classesWith (fun G : FiniteGrp.{0} => HasCentralElementarySquares G) 128 \
      (doubleClass '' (cls '' {G : FiniteGrp.{0} | Nat.card G = 64}))).ncard :=
  order_one_twenty_eight_retained_class_two_ge_of_class_counts 12 561 90 9 28 54
    twelve_le_spanning_classes_three_four
    five_hundred_sixty_one_le_spanning_classes_four_three
    ninety_le_spanning_classes_five_two
    nine_le_spanning_classes_six_one
    spanning_classes_three_three_card_le_twenty_eight
    order_sixty_four_four_two_classes_le_fifty_four

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.five_hundred_eighty_three_le_order_one_twenty_eight_retained_class_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.five_hundred_eighty_three_le_order_one_twenty_eight_retained_class_two
