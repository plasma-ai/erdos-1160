module

public import Erdos1160.FiniteChiefQuotientBounds
import Erdos1160.External.Burnside.Burnside
import Erdos1160.Order1296Count
import Erdos1160.Order864TightCount
import Erdos1160.OrderEightyOneCount
import Erdos1160.OrderOneHundredSixtyTwoSharp
import Erdos1160.OrderSixHundredFortyEight
import Erdos1160.OrderThirtyTwoRootMerge
import Erdos1160.OrderThreeHundredTwentyFourCubeOneBound
import Erdos1160.OrderTwoHundredEightyEightOddKernelSharp

/-!
# Groups of order 2592

The group order has only two prime divisors. Each elementary chief
factor leaves a quotient with a checked count.
-/

public section

open Finset

namespace Erdos1160

private def chiefOrders : Finset ℕ := {2, 3, 4, 8, 9, 16, 27, 32, 81}

private def quotientCap : ℕ → ℕ
  | 2 => 2478391546927
  | 3 => 96252704
  | 4 => 1281913496
  | 8 => 187311
  | 9 => 564702
  | 16 => 960
  | 27 => 309
  | 32 => 15
  | 81 => 51
  | _ => 0

private theorem quotient_count_le (d : ℕ) (hd : d ∈ chiefOrders) : g (2592 / d) ≤ quotientCap d := by
  simp only [chiefOrders, mem_insert, mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g_order1296_le
  · exact order864_le_96252704
  · exact g_six_hundred_forty_eight_le
  · exact g_three_hundred_twenty_four_le_187311
  · exact g_two_hundred_eighty_eight_le_564702
  · exact g_one_hundred_sixty_two_le_960
  · exact g_ninety_six_le_three_hundred_nine
  · exact g_eighty_one_le_15
  · exact g_thirty_two_le_fifty_one

/-- Groups of order 2592 contribute at most 5,942,733,019,776,895 isomorphism classes. -/
theorem g_order2592_le : g 2592 ≤ 5942733019776895 := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hsolv (G : FiniteGrp.{0}) (hG : Nat.card G = 2592) : Group.IsSolvable G :=
    burnside_solvable (p := 2) (q := 3) (a := 5) (b := 4) hG
  exact (g_le_sum_finiteChiefQuotients (by decide) hsolv chiefOrders (by decide +kernel)
    quotientCap quotient_count_le).trans_eq (by decide +kernel)

end Erdos1160

/-- info: 'Erdos1160.g_order2592_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_order2592_le
