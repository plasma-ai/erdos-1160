module

public import Erdos1160.OrderSixtyNormalFive
public import Erdos1160.OrderTwentyFour

/-!
# Groups of order 120 with a normal subgroup of order five

An action of an order-24 complement on the cyclic group of order five
kills its Sylow three subgroups and factors through a quotient of order
at most eight.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

private theorem card_actions_of_order_twenty_four_on_five_le (P : FiniteGrp.{0})
    (hP : Nat.card P = 24) : Nat.card (P →* MulAut (CyclicPrime 5)) ≤ 8 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let A : Sylow 3 P := default
  have hA : Nat.card A = 3 ∧ A.index = 8 := by
    simpa only [pow_one] using
      sylow_card_index_of_card_eq_prime_pow_mul A (a := 1) (k := 8) hP (by decide)
  have hc : (Nat.card A).Coprime (5 - 1) := by rw [hA.1]; decide
  exact (card_actions_on_prime_le_index_of_coprime 5 (A : Subgroup P) hc).trans_eq hA.2

/-- At most 264 group classes of order 120 have a normal subgroup of order five. -/
theorem normal_five_one_twenty_classes_le : gWith (HasNormalPrime 5) 120 ≤ 264 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  exact (normal_prime_classes_le_of_actions_le 5 24 8 (by decide)
    card_actions_of_order_twenty_four_on_five_le).trans (Nat.mul_le_mul_left 8 g_twenty_four_le_thirty_three)

end Erdos1160

/-- info: 'Erdos1160.normal_five_one_twenty_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_five_one_twenty_classes_le
