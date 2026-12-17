module

public import Erdos1160.FiniteChiefQuotientBounds
import Erdos1160.External.Burnside.Burnside
import Erdos1160.Order1296Count
import Erdos1160.Order1944Count
import Erdos1160.Order972Count
import Erdos1160.OrderFortyEightNormalThree
import Erdos1160.OrderFourHundredEightySixWeightedBound
import Erdos1160.OrderFourHundredThirtyTwoSharp
import Erdos1160.OrderOneHundredFortyFourSharp
import Erdos1160.OrderTwoHundredFortyThreeInversion
import Erdos1160.PointwiseSix

/-!
# Groups of order 3888

The group order has only two prime divisors. Each elementary chief
factor leaves a quotient with a checked count.
-/

public section

open Finset

namespace Erdos1160

private def chiefOrders : Finset ℕ := {2, 3, 4, 8, 9, 16, 27, 81, 243}

private def quotientCap : ℕ → ℕ
  | 2 => 27502538831720
  | 3 => 2478391546927
  | 4 => 741329133
  | 8 => 237032
  | 9 => 669172
  | 16 => 2310
  | 27 => 3112
  | 81 => 63
  | 243 => 14
  | _ => 0

private theorem quotient_count_le (d : ℕ) (hd : d ∈ chiefOrders) : g (3888 / d) ≤ quotientCap d := by
  simp only [chiefOrders, mem_insert, mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g_order1944_le
  · exact g_order1296_le
  · exact g_order972_le
  · exact g_four_hundred_eighty_six_le_237032
  · exact g_four_hundred_thirty_two_le_669172
  · exact g_order243_le_2310
  · exact g_one_hundred_forty_four_le_3112
  · exact g_forty_eight_le_sixty_three
  · exact g_sixteen_le_fourteen

/-- Groups of order 3888 contribute at most 2,343,504,598,291,424,914 isomorphism classes. -/
theorem g_order3888_le : g 3888 ≤ 2343504598291424914 := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hsolv (G : FiniteGrp.{0}) (hG : Nat.card G = 3888) : Group.IsSolvable G :=
    burnside_solvable (p := 2) (q := 3) (a := 4) (b := 5) hG
  exact (g_le_sum_finiteChiefQuotients (by decide) hsolv chiefOrders (by decide +kernel)
    quotientCap quotient_count_le).trans_eq (by decide +kernel)

end Erdos1160

/-- info: 'Erdos1160.g_order3888_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_order3888_le
