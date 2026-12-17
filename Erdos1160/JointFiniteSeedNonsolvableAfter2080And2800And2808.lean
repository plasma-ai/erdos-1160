module

public import Erdos1160.JointFiniteSeedNonsolvableRemainingOrders

import all Erdos1160.JointFiniteSeedNonsolvableRemainingOrders
import Erdos1160.Order2080Solvable
import Erdos1160.Order2800Solvable
import Erdos1160.Order2808Solvable

/-!
# Removing orders 2080, 2800 and 2808 from the exponent-twelve subtotal
-/

public section

open Finset

namespace Erdos1160

private def solvableOrders : Finset ℕ := {2080, 2800, 2808}

/-- The 23 remaining orders after removing three solvable orders. -/
def finiteSeedTwelveNonsolvableAfter2080And2800And2808Orders : Finset ℕ :=
  finiteSeedTwelveNonsolvableRemainingOrderTable \ solvableOrders

private theorem solvable_of_mem_solvableOrders {n : ℕ} (hn : n ∈ solvableOrders)
    (G : FiniteGrp.{0}) (hG : Nat.card G = n) : Group.IsSolvable G := by
  simp only [solvableOrders, mem_insert, mem_singleton] at hn
  rcases hn with rfl | rfl | rfl
  · exact order2080_isSolvable G hG
  · exact isSolvable_of_card_dvd_2800 G (hG.symm ▸ dvd_rfl)
  · exact isSolvable_of_card_dvd_order2808 G (hG.symm ▸ dvd_rfl)

private theorem nonsolvable_count_eq_zero_of_mem_solvableOrders {n : ℕ} (hn : n ∈ solvableOrders) :
    gWith (fun G => ¬ Group.IsSolvable G) n = 0 := by
  have he : {G : FiniteGrp.{0} | Nat.card G = n ∧ ¬ Group.IsSolvable G} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro G ⟨hG, hns⟩
    exact hns (solvable_of_mem_solvableOrders hn G hG)
  simp [gWith, he]

private theorem nonsolvable_remaining_sum_le_of_after_solvableOrders
    (h : (∑ n ∈ finiteSeedTwelveNonsolvableAfter2080And2800And2808Orders,
      gWith (fun G => ¬ Group.IsSolvable G) n) ≤ 188448468820745125661) :
    (∑ n ∈ finiteSeedTwelveNonsolvableRemainingOrderTable,
      gWith (fun G => ¬ Group.IsSolvable G) n) ≤ 188448468820745125661 := by
  have hsub : solvableOrders ⊆ finiteSeedTwelveNonsolvableRemainingOrderTable := by decide +kernel
  have hzero : (∑ n ∈ solvableOrders, gWith (fun G => ¬ Group.IsSolvable G) n) = 0 :=
    sum_eq_zero fun _ hn => nonsolvable_count_eq_zero_of_mem_solvableOrders hn
  rw [← sum_sdiff hsub, hzero, Nat.add_zero]
  exact h

/-- The exponent-twelve comparison follows from the remaining 23 nonsolvable rows. -/
theorem finiteCumulative_thirteen_of_nonsolvable_after_orders2080_and_2800_and_2808_of_subset
    (hsub : finiteSeedTwelveAfterTwiceSixtyPrimeOrders ⊆ cumulativeTwelveRemainingOrderTable)
    (h : (∑ n ∈ finiteSeedTwelveNonsolvableAfter2080And2800And2808Orders,
      gWith (fun G => ¬ Group.IsSolvable G) n) ≤ 188448468820745125661) : FiniteCumulative 13 :=
  finiteCumulative_thirteen_of_nonsolvable_remaining_orders_of_subset hsub
    (nonsolvable_remaining_sum_le_of_after_solvableOrders h)

end Erdos1160

/--
info: 'Erdos1160.finiteCumulative_thirteen_of_nonsolvable_after_orders2080_and_2800_and_2808_of_subset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.finiteCumulative_thirteen_of_nonsolvable_after_orders2080_and_2800_and_2808_of_subset
