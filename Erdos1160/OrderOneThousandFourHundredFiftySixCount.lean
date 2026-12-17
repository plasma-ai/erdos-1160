module

public import Erdos1160.OrderOneThousandFourHundredFiftySixSylow

import Erdos1160.OrderFortyEightNormalThree
import Erdos1160.OrderOneHundredTwelve
import Erdos1160.OrderSixtyNormalFive
import Erdos1160.PrimeCofactor

/-!
# The normal prime families at order 1456

For each normal prime subgroup, the other odd Sylow subgroup in the
complement acts trivially. Each complement therefore has at most sixteen
actions on the normal prime subgroup.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

/-- Every group of order 208 has a normal Sylow thirteen subgroup, giving at most 224 classes. -/
theorem g_two_hundred_eight_le_two_hundred_twenty_four : g 208 ≤ 224 := by
  have hfinite : ∀ d : Fin 17, d.val ∣ 16 → d.val ≡ 1 [MOD 13] → d.val = 1 := by
    decide +kernel
  have hcount (d : ℕ) (hd : d ∣ 16) (hm : d ≡ 1 [MOD 13]) : d = 1 :=
    hfinite ⟨d, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd hm
  exact (g_prime_mul_le_of_unique_sylow_count (p := 13) (m := 16)
    (by decide) (by decide) hcount).trans (Nat.mul_le_mul_left 16 g_sixteen_le_fourteen)

/-- A normal subgroup of order seven occurs in at most 3584 classes at order 1456. -/
theorem gWith_normal_seven_order_one_thousand_four_hundred_fifty_six_le :
    gWith (HasNormalPrime 7) 1456 ≤ 3584 := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  have h := normal_prime_classes_le_of_actions_le 7 208 16 (by decide) (fun Q hQ => by
    let P : Sylow 13 Q := default
    have hP := sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 16) hQ (by decide)
    have hc : (Nat.card P).Coprime (7 - 1) := by rw [hP.1]; decide
    exact (card_actions_on_prime_le_index_of_coprime 7 (P : Subgroup Q) hc).trans_eq hP.2)
  exact h.trans (Nat.mul_le_mul_left 16 g_two_hundred_eight_le_two_hundred_twenty_four)

/-- A normal subgroup of order thirteen occurs in at most 1120 classes at order 1456. -/
theorem gWith_normal_thirteen_order_one_thousand_four_hundred_fifty_six_le :
    gWith (HasNormalPrime 13) 1456 ≤ 1120 := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  have h := normal_prime_classes_le_of_actions_le 13 112 16 (by decide) (fun Q hQ => by
    let P : Sylow 7 Q := default
    have hP := sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 16) hQ (by decide)
    have hc : (Nat.card P).Coprime (13 - 1) := by rw [hP.1]; decide
    exact (card_actions_on_prime_le_index_of_coprime 13 (P : Subgroup Q) hc).trans_eq hP.2)
  exact h.trans (Nat.mul_le_mul_left 16 g_one_hundred_twelve_le_seventy)

/-- The two normal Sylow families contain at most 4704 classes at order 1456. -/
theorem g_one_thousand_four_hundred_fifty_six_le : g 1456 ≤ 4704 := by
  let A := classesWith (HasNormalPrime 7) 1456
  let B := classesWith (HasNormalPrime 13) 1456
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 1456} ⊆ A ∪ B := by
    rintro _ ⟨G, hG, rfl⟩
    rcases has_normal_seven_or_thirteen_of_card_one_thousand_four_hundred_fifty_six G hG with
      hG7 | hG13
    · exact Or.inl ⟨G, ⟨hG, hG7⟩, rfl⟩
    · exact Or.inr ⟨G, ⟨hG, hG13⟩, rfl⟩
  calc
    _ ≤ (A ∪ B).ncard :=
      Set.ncard_le_ncard hcover ((classesWith_finite _ _).union (classesWith_finite _ _))
    _ ≤ A.ncard + B.ncard := Set.ncard_union_le _ _
    _ ≤ 4704 := Nat.add_le_add
      gWith_normal_seven_order_one_thousand_four_hundred_fifty_six_le
      gWith_normal_thirteen_order_one_thousand_four_hundred_fifty_six_le

/--
info: 'Erdos1160.g_one_thousand_four_hundred_fifty_six_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms g_one_thousand_four_hundred_fifty_six_le

end Erdos1160
