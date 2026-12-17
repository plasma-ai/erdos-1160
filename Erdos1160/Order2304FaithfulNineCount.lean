module

public import Erdos1160.Order2304CoreCount
public import Erdos1160.OrderThirtyTwoFaithfulNineNormalizer

import Erdos1160.DihedralBinaryKernelCount
import Erdos1160.Order1152CoreAutomorphismBounds
import Erdos1160.OrderNinetySixNormalThree
import Erdos1160.OrderSeventyTwo
import all Erdos1160.Order1152MixedCoreCounts

/-!
# The order-2304 count with the faithful order-nine normalizer bound
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- The mixed core of order 32 contributes at most 46,442,526,732,328,108,032 classes. -/
theorem order2304_core_three_le_of_faithful_nine :
    gWith (HallNineCoreCounted 8 3 Order2304CoreRank) 2304 ≤ 46442526732328108032 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h := hall_nine_core_counted_le_of_order_nine_normalizers 8 3 Order2304CoreRank
    (B := 9) (D := 256) (C := 2) (by decide)
    (fun N hN _ S => card_sylow_three_mulAut_le_nine_of_rank (IsPGroup.of_card hN)
      (rank_le_of_card_two_pow N hN) S)
    (fun _ hN _ U hU => card_normalizerSylowTwo_order32_le_of_card_nine hN U hU)
    (by decide)
  have hK : gWith Order2304CoreRank (2 ^ (8 - 3)) ≤ 7 := g_thirty_two_rank_ge_four_le_seven
  have hb : g (2 ^ 3 * 9) ≤ 291 := g_seventy_two_le_two_hundred_ninety_one
  let factor : ℕ := 9 ^ 2 * 256 ^ 3 * 2 ^ (2 ^ 3 * 3)
  have hbound : 7 * (291 * factor) = 46442526732328108032 := by norm_num [factor]
  exact order1152_core_mul_le (factor := factor) h hK hb hbound

/-- There are at most 161,834,531,424,564,049,706 isomorphism classes at order 2304. -/
theorem g_order2304_le_sharp : g 2304 ≤ 161834531424564049706 :=
  g_order2304_le_of_core_three order2304_core_three_le_of_faithful_nine

end Erdos1160

/--
info: 'Erdos1160.g_order2304_le_sharp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_order2304_le_sharp
