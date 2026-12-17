module

public import Erdos1160.FiniteChiefQuotientBounds
import Erdos1160.External.Burnside.Burnside
import Erdos1160.OrderEightHundred
import Erdos1160.OrderFiveHundredSharp
import Erdos1160.OrderOneHundredSixtySharp
import Erdos1160.OrderOneThousand
import Erdos1160.OrderOneTwentyFiveCount
import Erdos1160.OrderThirtyTwoRootMerge
import Erdos1160.OrderTwoThousandCount

/-!
# Groups of order 4000

The group order has only two prime divisors. Each elementary chief
factor leaves a quotient with a checked count.
-/

public section

open Finset

namespace Erdos1160

private def chiefOrders : Finset ℕ := {2, 4, 5, 8, 16, 25, 32, 125}

private def quotientCap : ℕ → ℕ
  | 2 => 18790490670
  | 4 => 6809792
  | 5 => 21781184
  | 8 => 163840
  | 16 => 640
  | 25 => 1894
  | 32 => 5
  | 125 => 51
  | _ => 0

private theorem quotient_count_le (d : ℕ) (hd : d ∈ chiefOrders) : g (4000 / d) ≤ quotientCap d := by
  simp only [chiefOrders, mem_insert, mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g_two_thousand_le
  · exact g_one_thousand_le_6809792
  · exact g_eight_hundred_le_21781184
  · exact g_five_hundred_le_163840
  · exact g_two_hundred_fifty_le_640
  · exact g_one_hundred_sixty_le_1894
  · exact g_one_hundred_twenty_five_le_five
  · exact g_thirty_two_le_fifty_one

/-- Groups of order 4000 contribute at most 49,354,442,056,337 isomorphism classes. -/
theorem g_order4000_le : g 4000 ≤ 49354442056337 := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hsolv (G : FiniteGrp.{0}) (hG : Nat.card G = 4000) : Group.IsSolvable G :=
    burnside_solvable (p := 2) (q := 5) (a := 5) (b := 3) hG
  exact (g_le_sum_finiteChiefQuotients (by decide) hsolv chiefOrders (by decide +kernel)
    quotientCap quotient_count_le).trans_eq (by decide +kernel)

end Erdos1160

/-- info: 'Erdos1160.g_order4000_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_order4000_le
