module

public import Erdos1160.OrderOneThousandFiftySixSylow

import Erdos1160.OrderSixtyNormalFive
import Erdos1160.OrderThirtyTwoRootMerge

/-!
# Groups of order 1056

The normal Sylow eleven subgroup splits over the complement of order 96.
A Sylow three subgroup of the complement acts trivially on that kernel.
-/

@[expose] public section

namespace Erdos1160

/-- There are at most 9,888 isomorphism classes of groups of order 1056. -/
theorem g_one_thousand_fifty_six_le : g 1056 ≤ 9888 := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have horders : {G : FiniteGrp.{0} | Nat.card G = 1056} =
      {G : FiniteGrp.{0} | Nat.card G = 1056 ∧ HasNormalPrime 11 G} := by
    ext G
    exact ⟨fun h => ⟨h, has_normal_eleven_of_card_one_thousand_fifty_six G h⟩, And.left⟩
  have hcount := normal_prime_classes_le_of_actions_le 11 96 32 (by decide) (fun Q hQ => by
    let P : Sylow 3 Q := default
    have hP := sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 32) hQ (by decide)
    have hc : (Nat.card P).Coprime (11 - 1) := by rw [hP.1]; decide
    exact (card_actions_on_prime_le_index_of_coprime 11 (P : Subgroup Q) hc).trans_eq hP.2)
  calc
    g 1056 = gWith (HasNormalPrime 11) 1056 := by
      unfold g gWith
      rw [horders]
    _ ≤ 32 * g 96 := hcount
    _ ≤ 9888 := Nat.mul_le_mul_left 32 g_ninety_six_le_three_hundred_nine

/--
info: 'Erdos1160.g_one_thousand_fifty_six_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms g_one_thousand_fifty_six_le

end Erdos1160
