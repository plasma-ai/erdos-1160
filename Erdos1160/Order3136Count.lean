module

public import Erdos1160.FiniteChiefQuotientBounds
import Erdos1160.External.Burnside.Burnside
import Erdos1160.OrderFourHundredFortyEightSharp
import Erdos1160.OrderOneHundredNinetySixSharp
import Erdos1160.OrderOneThousandFiveHundredSixtyEight
import Erdos1160.OrderSevenHundredEightyFour
import Erdos1160.OrderSixtyFourRankTwoDeduplicated
import Erdos1160.OrderThreeHundredNinetyTwoRankBound
import Erdos1160.OrderTwicePrimeSquare
import Erdos1160.PrimeSquareAndFifteen

/-!
# Groups of order 3136

The group order has only two prime divisors. Each elementary chief
factor leaves a quotient with a checked count.
-/

public section

open Finset

namespace Erdos1160

private def chiefOrders : Finset ℕ := {2, 4, 7, 8, 16, 32, 49, 64}

private def quotientCap : ℕ → ℕ
  | 2 => 476711488
  | 4 => 29388352
  | 7 => 77964
  | 8 => 76266
  | 16 => 712
  | 32 => 5
  | 49 => 267
  | 64 => 2
  | _ => 0

private theorem quotient_count_le (d : ℕ) (hd : d ∈ chiefOrders) : g (3136 / d) ≤ quotientCap d := by
  simp only [chiefOrders, mem_insert, mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g_one_thousand_five_hundred_sixty_eight_le
  · exact g_seven_hundred_eighty_four_le
  · exact g_four_hundred_forty_eight_le_77964
  · exact g_three_hundred_ninety_two_le_of_complement_rank
  · exact g_one_hundred_ninety_six_le_712
  · exact g_twice_prime_sq_le_five Nat.prime_seven (by decide)
  · exact g_sixty_four_le_267
  · exact (g_prime_sq Nat.prime_seven).le

/-- Groups of order 3136 contribute at most 24,183,140,566,512,482 isomorphism classes. -/
theorem g_order3136_le : g 3136 ≤ 24183140566512482 := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hsolv (G : FiniteGrp.{0}) (hG : Nat.card G = 3136) : Group.IsSolvable G :=
    burnside_solvable (p := 2) (q := 7) (a := 6) (b := 2) hG
  exact (g_le_sum_finiteChiefQuotients (by decide) hsolv chiefOrders (by decide +kernel)
    quotientCap quotient_count_le).trans_eq (by decide +kernel)

end Erdos1160

/-- info: 'Erdos1160.g_order3136_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_order3136_le
