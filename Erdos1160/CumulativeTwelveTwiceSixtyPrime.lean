module

public import Erdos1160.TwiceSixtyPrimeSylowCover
public import Erdos1160.NormalPrimeActionDivisors
import Erdos1160.OrderOneTwentySharp
import Erdos1160.OrderTwentyFourTight
import all Erdos1160.OrderTenTwiceOddNormalPrime
import all Erdos1160.SmallSylowImagePrimeCounts

/-!
# Two counts with a normal Sylow subgroup at five or a larger prime
-/

@[expose] public section

open Finset

namespace Erdos1160

private theorem quotient_at_twenty_four_mul {p b : ℕ} [Fact p.Prime] (hc : p.Coprime 24)
    (hcount : ∀ d : Fin 25, d.val ∣ 24 → d.val ≡ 1 [MOD p] → d.val = 1)
    (hact : ∀ d ∈ (24 : ℕ).divisors, (∀ r ∈ d.primeFactors, r ∣ p - 1) → d ≤ b) :
    g (p * 24) ≤ b * 18 := by
  exact (g_le_of_normal_prime_and_action_cap (Fact.out : p.Prime) hc
    (hasNormalPrime_of_unique_count_fin (Fact.out : p.Prime) (by decide) hc hcount)
    (card_actions_on_prime_le_of_divisor_bound hact)).trans (Nat.mul_le_mul_left _ g_twenty_four_le_eighteen)

/-- The normal-five and normal-nineteen branches contribute at most 3456 and 1152. -/
theorem g_order2280_le : g 2280 ≤ 4608 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let : Fact (Nat.Prime 19) := ⟨by decide⟩
  have h456 : g 456 ≤ 432 := quotient_at_twenty_four_mul (p := 19) (b := 24)
    (by decide) (by decide +kernel) (by decide +kernel)
  refine (le_two_prime_counts order2280_normal_five_or_nineteen).trans
    (Nat.add_le_add (b := 3456) (d := 1152) ?_ ?_)
  · exact (normal_prime_classes_le_of_actions_le 5 456 8 (by decide)
      (card_actions_on_prime_le_of_divisor_bound (by decide +kernel))).trans (Nat.mul_le_mul_left _ h456)
  · exact (normal_prime_classes_le_of_actions_le 19 120 24 (by decide)
      (card_actions_on_prime_le_of_divisor_bound (by decide +kernel))).trans
      (Nat.mul_le_mul_left _ g_one_hundred_twenty_le_forty_eight)

/-- The normal-five and normal-twenty-nine branches contribute at most 1152 and 384. -/
theorem g_order3480_le : g 3480 ≤ 1536 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let : Fact (Nat.Prime 29) := ⟨by decide⟩
  have h696 : g 696 ≤ 144 := quotient_at_twenty_four_mul (p := 29) (b := 8)
    (by decide) (by decide +kernel) (by decide +kernel)
  refine (le_two_prime_counts order3480_normal_five_or_twenty_nine).trans
    (Nat.add_le_add (b := 1152) (d := 384) ?_ ?_)
  · exact (normal_prime_classes_le_of_actions_le 5 696 8 (by decide)
      (card_actions_on_prime_le_of_divisor_bound (by decide +kernel))).trans (Nat.mul_le_mul_left _ h696)
  · exact (normal_prime_classes_le_of_actions_le 29 120 8 (by decide)
      (card_actions_on_prime_le_of_divisor_bound (by decide +kernel))).trans
      (Nat.mul_le_mul_left _ g_one_hundred_twenty_le_forty_eight)

/-- The two residual orders with a section of order sixty times a prime. -/
def cumulativeTwelveTwiceSixtyPrimeOrders : Finset ℕ := {2280, 3480}

/-- Together the two orders contribute at most 6144 classes. -/
theorem cumulative_twelve_twice_sixty_prime_subtotal_le :
    ∑ n ∈ cumulativeTwelveTwiceSixtyPrimeOrders, g n ≤ 6144 := by
  simpa [cumulativeTwelveTwiceSixtyPrimeOrders] using Nat.add_le_add g_order2280_le g_order3480_le

end Erdos1160
