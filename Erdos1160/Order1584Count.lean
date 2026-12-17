module

public import Erdos1160.Order1584Sylow

import Erdos1160.OrderOneHundredFortyFourSharp
import Erdos1160.OrderSixtyNormalFive

/-!
# Groups of order 1584
-/

@[expose] public section

namespace Erdos1160

private theorem card_order144_actions_on_eleven_le
    (P : FiniteGrp.{0}) (hP : Nat.card P = 144) :
    Nat.card (P →* MulAut (CyclicPrime 11)) ≤ 16 := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let Q : Sylow 3 P := default
  have hQ := sylow_card_index_of_card_eq_prime_pow_mul Q (a := 2) (k := 16) hP (by decide)
  have hc : (Nat.card Q).Coprime (11 - 1) := by rw [hQ.1]; decide
  exact (card_actions_on_prime_le_index_of_coprime 11 (Q : Subgroup P) hc).trans_eq hQ.2

/-- There are at most 49,792 isomorphism classes of groups of order 1584. -/
theorem g_order1584_le : g 1584 ≤ 49792 := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  have horders : {G : FiniteGrp.{0} | Nat.card G = 1584} =
      {G : FiniteGrp.{0} | Nat.card G = 1584 ∧ HasNormalPrime 11 G} := by
    ext G
    exact ⟨fun h => ⟨h, order1584_has_normal_eleven G h⟩, And.left⟩
  calc
    g 1584 = gWith (HasNormalPrime 11) 1584 := by unfold g gWith; rw [horders]
    _ ≤ 16 * g 144 :=
      normal_prime_classes_le_of_actions_le 11 144 16 (by decide) card_order144_actions_on_eleven_le
    _ ≤ 49792 := Nat.mul_le_mul_left 16 g_one_hundred_forty_four_le_3112

end Erdos1160

/-- info: 'Erdos1160.g_order1584_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_order1584_le
