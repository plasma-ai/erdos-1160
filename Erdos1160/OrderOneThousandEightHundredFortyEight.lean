module

public import Erdos1160.OrderOneThousandEightHundredFortyEightSylow

import Erdos1160.Order264SharpFor792
import Erdos1160.OrderOneHundredSixtyEight
import Erdos1160.OrderSixtyNormalFive
import Erdos1160.SylowCore

/-!
# Groups of order 1848

The normal subgroup of order seven or eleven splits over a complement
of order 264 or 168. The other odd Sylow subgroup in the complement
acts trivially on the cyclic kernel.
-/

@[expose] public section

namespace Erdos1160

private theorem gWith_normal_seven_order_one_thousand_eight_hundred_forty_eight_le :
    gWith (HasNormalPrime 7) 1848 ≤ 6336 := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hcount := normal_prime_classes_le_of_actions_le 7 264 24 (by decide) (fun Q hQ => by
    let P : Sylow 11 Q := default
    have hP := sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 24) hQ (by decide)
    have hc : (Nat.card P).Coprime (7 - 1) := by rw [hP.1]; decide
    exact (card_actions_on_prime_le_index_of_coprime 7 (P : Subgroup Q) hc).trans_eq hP.2)
  exact hcount.trans (Nat.mul_le_mul_left 24 g_two_hundred_sixty_four_le_264)

private theorem gWith_normal_eleven_order_one_thousand_eight_hundred_forty_eight_le :
    gWith (HasNormalPrime 11) 1848 ≤ 33600 := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hcount := normal_prime_classes_le_of_actions_le 11 168 24 (by decide) (fun Q hQ => by
    let P : Sylow 7 Q := default
    have hP := sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 24) hQ (by decide)
    have hc : (Nat.card P).Coprime (11 - 1) := by rw [hP.1]; decide
    exact (card_actions_on_prime_le_index_of_coprime 11 (P : Subgroup Q) hc).trans_eq hP.2)
  exact hcount.trans (Nat.mul_le_mul_left 24 g_one_hundred_sixty_eight_le_1400)

/-- There are at most 39,936 isomorphism classes of groups of order 1848. -/
theorem g_one_thousand_eight_hundred_forty_eight_le : g 1848 ≤ 39936 := by
  let A := classesWith (HasNormalPrime 7) 1848
  let B := classesWith (HasNormalPrime 11) 1848
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 1848} ⊆ A ∪ B := by
    rintro _ ⟨G, hG, rfl⟩
    rcases order1848_has_normal_seven_or_eleven G hG with h7 | h11
    · exact Or.inl ⟨G, ⟨hG, h7⟩, rfl⟩
    · exact Or.inr ⟨G, ⟨hG, h11⟩, rfl⟩
  calc
    _ ≤ (A ∪ B).ncard := Set.ncard_le_ncard hcover
      ((classesWith_finite _ _).union (classesWith_finite _ _))
    _ ≤ A.ncard + B.ncard := Set.ncard_union_le _ _
    _ ≤ _ := Nat.add_le_add gWith_normal_seven_order_one_thousand_eight_hundred_forty_eight_le
      gWith_normal_eleven_order_one_thousand_eight_hundred_forty_eight_le

/--
info: 'Erdos1160.g_one_thousand_eight_hundred_forty_eight_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms g_one_thousand_eight_hundred_forty_eight_le

end Erdos1160
