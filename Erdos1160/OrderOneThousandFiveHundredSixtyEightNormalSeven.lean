module

public import Erdos1160.NormalPrime

import Erdos1160.OrderSixtyNormalFive
import all Erdos1160.OrderThreeHundredSixtyNormalPrime
import Erdos1160.OrderTwoHundredTwentyFour
import Erdos1160.SylowCore

/-!
# Normal subgroups of order seven at order 1568

The quotient has order 224. Its Sylow seven subgroup restricts the actions
on the cyclic kernel and controls the extension classes for each action.
-/

@[expose] public section

namespace Erdos1160

/-- At most 723,520 classes of order 1568 have a normal subgroup of order seven. -/
theorem gWith_normal_seven_order_one_thousand_five_hundred_sixty_eight_le :
    gWith (HasNormalPrime 7) 1568 ≤ 723520 := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have h := normal_prime_le_of_fixed_quotient_bound 7 224 224 fun Q hQ => by
    let P : Sylow 7 Q := default
    obtain ⟨hP, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P
      (a := 1) (k := 32) hQ (by decide)
    have hA : Nat.card (Q →* MulAut (CyclicPrime 7)) ≤ 32 :=
      (card_actions_on_prime_le_index_of_coprime 7 (P : Subgroup Q)
        (by rw [hP]; decide)).trans_eq hi
    have he := prime_kernel_extensions_le_of_sylow_restriction 7 32 1 32 Q hQ (by decide) hA
    have hnum : 32 * 7 ^ ((1 : ℕ) + 1).choose 2 = 224 := by decide
    simpa only [hQ, hnum] using he
  exact h.trans (Nat.mul_le_mul_left 224 g_two_hundred_twenty_four_le)

end Erdos1160

/--
info: 'Erdos1160.gWith_normal_seven_order_one_thousand_five_hundred_sixty_eight_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_normal_seven_order_one_thousand_five_hundred_sixty_eight_le
