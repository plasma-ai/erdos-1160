module

public import Erdos1160.NormalPrime
import all Erdos1160.OrderThreeHundredSixtyNormalPrime
import Erdos1160.OrderSixtyNormalFive
import Erdos1160.SylowCore

/-!
# The normal order-three family at order 1728

Restriction to an order-nine Sylow subgroup records three relator defects.
The quotient action on the cyclic kernel has at most sixty-four choices.
-/

@[expose] public section

namespace Erdos1160

/-- The normal order-three family has at most 1728 classes per quotient class. -/
theorem order1728_normal_three_le : gWith HasNormalThree 1728 ≤ 1728 * g 576 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  apply normal_prime_le_of_fixed_quotient_bound 3 576 1728
  intro Q hQ
  let P : Sylow 3 Q := default
  have hQ' : Nat.card Q = 3 ^ 2 * 64 := hQ
  obtain ⟨hP, hindex⟩ :=
    sylow_card_index_of_card_eq_prime_pow_mul P hQ' (by decide)
  have hact : Nat.card (Q →* MulAut (CyclicPrime 3)) ≤ 64 :=
    (card_actions_on_prime_le_index_of_coprime 3 (P : Subgroup Q)
      (by rw [hP]; decide)).trans_eq hindex
  have h := prime_kernel_extensions_le_of_sylow_restriction 3 64 2 64 Q hQ' (by decide) hact
  rw [hQ] at h
  exact h

/-- info: 'Erdos1160.order1728_normal_three_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms order1728_normal_three_le

end Erdos1160
