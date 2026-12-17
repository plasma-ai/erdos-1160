module

public import Erdos1160.OrderOneThousandFiveHundredSixtyEightNormalFortyNine
public import Erdos1160.OrderOneThousandFiveHundredSixtyEightNormalSeven
public import Erdos1160.OrderSevenHundredEightyFourSylow

/-!
# Groups of order 1568
-/

@[expose] public section

namespace Erdos1160

/-- There are at most 476,711,488 isomorphism classes of groups of order 1568. -/
theorem g_one_thousand_five_hundred_sixty_eight_le : g 1568 ≤ 476711488 := by
  let A := classesWith (HasNormalPrime 7) 1568
  let B := classesWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 49) 1568
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 1568} ⊆ A ∪ B := by
    rintro _ ⟨G, hG, rfl⟩
    obtain ⟨N, hN, h | h⟩ :=
      exists_normal_seven_or_forty_nine_of_card_two_pow_mul_forty_nine (a := 5) (by decide) hG
    · exact Or.inl ⟨G, ⟨hG, N, hN, h⟩, rfl⟩
    · exact Or.inr ⟨G, ⟨hG, N, hN, h⟩, rfl⟩
  calc
    _ ≤ (A ∪ B).ncard := Set.ncard_le_ncard hcover
      ((classesWith_finite _ _).union (classesWith_finite _ _))
    _ ≤ A.ncard + B.ncard := Set.ncard_union_le _ _
    _ ≤ _ := Nat.add_le_add gWith_normal_seven_order_one_thousand_five_hundred_sixty_eight_le
      gWith_normal_forty_nine_order_one_thousand_five_hundred_sixty_eight_le

end Erdos1160

/--
info: 'Erdos1160.g_one_thousand_five_hundred_sixty_eight_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_one_thousand_five_hundred_sixty_eight_le
