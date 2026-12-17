module

public import Erdos1160.NormalPrime

import Erdos1160.OrderOneHundredSixtyEight
import Erdos1160.OrderSixtyNormalFive
import all Erdos1160.OrderThreeHundredSixtyNormalPrime

/-!
# Normal subgroups of order seven at order 1176

The quotient has order 168. Its Sylow seven subgroup restricts the actions
on the cyclic kernel and controls the extension classes for each action.
-/

@[expose] public section

namespace Erdos1160

/-- At most 235,200 classes of order 1176 have a normal subgroup of order seven. -/
theorem gWith_normal_seven_order_one_thousand_one_hundred_seventy_six_le :
    gWith (HasNormalPrime 7) 1176 ≤ 235200 := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have h := normal_prime_le_of_fixed_quotient_bound 7 168 168 fun Q hQ => by
    let P : Sylow 7 Q := default
    obtain ⟨hP, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P
      (a := 1) (k := 24) hQ (by decide)
    have hA : Nat.card (Q →* MulAut (CyclicPrime 7)) ≤ 24 :=
      (card_actions_on_prime_le_index_of_coprime 7 (P : Subgroup Q)
        (by rw [hP]; decide)).trans_eq hi
    have he := prime_kernel_extensions_le_of_sylow_restriction 7 24 1 24 Q hQ (by decide) hA
    have hnum : 24 * 7 ^ ((1 : ℕ) + 1).choose 2 = 168 := by decide
    simpa only [hQ, hnum] using he
  exact h.trans (Nat.mul_le_mul_left 168 g_one_hundred_sixty_eight_le_1400)

/--
info: 'Erdos1160.gWith_normal_seven_order_one_thousand_one_hundred_seventy_six_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gWith_normal_seven_order_one_thousand_one_hundred_seventy_six_le

end Erdos1160
