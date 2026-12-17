module

public import Erdos1160.FiniteChiefQuotientBounds
import Erdos1160.External.Burnside.Burnside
import Erdos1160.Order972Count
import Erdos1160.OrderFourAndSix
import Erdos1160.OrderOneHundredEightSharp
import Erdos1160.OrderSevenHundredTwentyNine
import Erdos1160.OrderThirtySix
import Erdos1160.OrderThousandFourHundredFiftyEight
import Erdos1160.OrderThreeHundredTwentyFourCubeOneBound
import Erdos1160.OrderTwelve

/-!
# Groups of order 2916

The group order has only two prime divisors. Each elementary chief
factor leaves a quotient with a checked count.
-/

public section

open Finset

namespace Erdos1160

private def chiefOrders : Finset ℕ := {2, 3, 4, 9, 27, 81, 243, 729}

private def quotientCap : ℕ → ℕ
  | 2 => 2679151395624
  | 3 => 741329133
  | 4 => 2951623314
  | 9 => 187311
  | 27 => 99
  | 81 => 50
  | 243 => 7
  | 729 => 2
  | _ => 0

private theorem quotient_count_le (d : ℕ) (hd : d ∈ chiefOrders) : g (2916 / d) ≤ quotientCap d := by
  simp only [chiefOrders, mem_insert, mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g_order1458_le
  · exact g_order972_le
  · exact g_seven_hundred_twenty_nine_le_inner_actions
  · exact g_three_hundred_twenty_four_le_187311
  · exact g_one_hundred_eight_le_99
  · exact g_thirty_six_le_fifty
  · exact g_twelve_le_seven
  · exact g_four.le

/-- Groups of order 2916 contribute at most 254,169,340,067,070,650 isomorphism classes. -/
theorem g_order2916_le : g 2916 ≤ 254169340067070650 := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hsolv (G : FiniteGrp.{0}) (hG : Nat.card G = 2916) : Group.IsSolvable G :=
    burnside_solvable (p := 2) (q := 3) (a := 2) (b := 6) hG
  exact (g_le_sum_finiteChiefQuotients (by decide) hsolv chiefOrders (by decide +kernel)
    quotientCap quotient_count_le).trans_eq (by decide +kernel)

end Erdos1160

/-- info: 'Erdos1160.g_order2916_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_order2916_le
