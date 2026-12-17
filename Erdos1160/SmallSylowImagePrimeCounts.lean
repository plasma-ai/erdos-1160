module

public import Erdos1160.NormalPrimeActionDivisors
public import Erdos1160.Order3276And3672NormalPrimes

import Erdos1160.Order1092Count
import Erdos1160.OrderOneHundredSixtySharp
import Erdos1160.OrderOneThousandTwoHundredTwentyFourSharp
import Erdos1160.OrderTwoHundredFiftyTwo
import Erdos1160.OrderTwoHundredSharp
import Erdos1160.OrderTwoHundredSixteenCompatible
import all Erdos1160.OrderTenTwiceOddNormalPrime
import all Erdos1160.OrderThreeHundredSixtyNormalPrime

/-!
# Four group counts from small Sylow action images

Restriction to a Sylow three subgroup bounds extensions with a normal
subgroup of order three. The remaining branches have a coprime kernel.
-/

public section

namespace Erdos1160

/-- A normal subgroup of order nineteen bounds the count at 3040. -/
theorem g_order3040_le : g 3040 ≤ 60608 := by
  let : Fact (Nat.Prime 19) := ⟨by decide⟩
  exact (g_le_of_normal_prime_and_action_cap (p := 19) (m := 160) (B := 32) (by decide) (by decide)
    (fun G hG => hasNormalNineteen_of_order3040_or_3800 G (Or.inl hG))
    (card_actions_on_prime_le_of_divisor_bound (by decide +kernel))).trans
    (Nat.mul_le_mul_left _ g_one_hundred_sixty_le_1894)

/-- A normal subgroup of order nineteen bounds the count at 3800. -/
theorem g_order3800_le : g 3800 ≤ 6144 := by
  let : Fact (Nat.Prime 19) := ⟨by decide⟩
  exact (g_le_of_normal_prime_and_action_cap (p := 19) (m := 200) (B := 8) (by decide) (by decide)
    (fun G hG => hasNormalNineteen_of_order3040_or_3800 G (Or.inr hG))
    (card_actions_on_prime_le_of_divisor_bound (by decide +kernel))).trans
    (Nat.mul_le_mul_left _ g_two_hundred_le_768)

/-- Conjugation actions and restriction to a Sylow subgroup of the quotient
bound the extensions with a normal prime kernel. -/
theorem normal_prime_classes_le_of_sylow_and_divisor_bound {p a m b : ℕ} [Fact p.Prime]
    (hm : ¬ p ∣ m) (hb : ∀ d ∈ (p ^ a * m).divisors, (∀ r ∈ d.primeFactors, r ∣ p - 1) → d ≤ b) :
    gWith (HasNormalPrime p) (p * (p ^ a * m)) ≤ (b * p ^ (a + 1).choose 2) * g (p ^ a * m) := by
  refine normal_prime_le_of_fixed_quotient_bound _ _ _ fun Q hQ => ?_
  have h := prime_kernel_extensions_le_of_sylow_restriction p m a b Q hQ hm
    (card_actions_on_prime_le_of_divisor_bound hb Q hQ)
  rwa [hQ] at h

private theorem le_two_prime_counts {n p q : ℕ}
    (h : ∀ G : FiniteGrp.{0}, Nat.card G = n → HasNormalPrime p G ∨ HasNormalPrime q G) :
    g n ≤ gWith (HasNormalPrime p) n + gWith (HasNormalPrime q) n := by
  apply (Set.ncard_le_ncard _ ((classesWith_finite _ n).union (classesWith_finite _ n))).trans
    (Set.ncard_union_le _ _)
  rintro _ ⟨G, hG, rfl⟩
  rcases h G hG with hp | hq
  · exact Or.inl ⟨G, ⟨hG, hp⟩, rfl⟩
  · exact Or.inr ⟨G, ⟨hG, hq⟩, rfl⟩

/-- The two possible prime kernels bound the count at 3276. -/
theorem g_order3276_le : g 3276 ≤ 69264 := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine (le_two_prime_counts order3276_normal_thirteen_or_three).trans
    (Nat.add_le_add (b := 64800) (d := 4464) ?_ ?_)
  · exact (normal_prime_classes_le_of_actions_le 13 252 36 (by decide)
      (card_actions_on_prime_le_of_divisor_bound (by decide +kernel))).trans
      (Nat.mul_le_mul_left _ g_two_hundred_fifty_two_le)
  · exact (normal_prime_classes_le_of_sylow_and_divisor_bound (p := 3) (a := 1) (m := 364) (b := 4)
      (by decide) (by decide +kernel)).trans (Nat.mul_le_mul_left _ order1092_le)

/-- The two possible prime kernels bound the count at 3672. -/
theorem g_order3672_le : g 3672 ≤ 8 * 2212 + 216 * 83266512 := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine (le_two_prime_counts order3672_normal_seventeen_or_three).trans (Nat.add_le_add ?_ ?_)
  · exact (normal_prime_classes_le_of_actions_le 17 216 8 (by decide)
      (card_actions_on_prime_le_of_divisor_bound (by decide +kernel))).trans
      (Nat.mul_le_mul_left _ g_two_hundred_sixteen_le_2212)
  · exact (normal_prime_classes_le_of_sylow_and_divisor_bound (p := 3) (a := 2) (m := 136) (b := 8)
      (by decide) (by decide +kernel)).trans (Nat.mul_le_mul_left _ g_one_thousand_two_hundred_twenty_four_sharp_le)

end Erdos1160
