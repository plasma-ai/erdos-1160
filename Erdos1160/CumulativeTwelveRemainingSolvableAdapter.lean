module

public import Erdos1160.Classes
public import Erdos1160.CumulativeTwelveRemainingSolvableSubtotal
public import Erdos1160.JointFiniteSeedAfterTwiceSixtyPrimeOrders

/-!
# The nonsolvable complement in the remaining exponent-twelve subtotal
-/

public section

open Finset

namespace Erdos1160

/-- The solvable part of the remaining exponent-twelve subtotal. -/
theorem finiteSeedTwelve_remaining_solvable_subtotal_le_of_subset
    (hsub : finiteSeedTwelveAfterTwiceSixtyPrimeOrders ⊆ cumulativeTwelveRemainingOrderTable) :
    (∑ n ∈ finiteSeedTwelveAfterTwiceSixtyPrimeOrders, gWith (fun E => Group.IsSolvable E) n) ≤
      18129667322933560670 :=
  (sum_le_sum_of_subset hsub).trans
    cumulative_twelve_remaining_order_table_solvable_subtotal_le

private theorem sum_g_le_of_solvable_and_nonsolvable (s : Finset ℕ) {A B : ℕ}
    (hsolv : (∑ n ∈ s, gWith (fun E => Group.IsSolvable E) n) ≤ A)
    (hnonsolv : (∑ n ∈ s, gWith (fun E => ¬ Group.IsSolvable E) n) ≤ B) :
    (∑ n ∈ s, g n) ≤ A + B := by
  simp_rw [g_eq_solvable_add_nonsolvable, sum_add_distrib]
  exact Nat.add_le_add hsolv hnonsolv

/-- The remaining exponent-twelve subtotal follows from the nonsolvable complement. -/
theorem finiteSeedTwelve_sum_le_of_nonsolvable_complement_of_subset
    (hsub : finiteSeedTwelveAfterTwiceSixtyPrimeOrders ⊆ cumulativeTwelveRemainingOrderTable)
    (h : (∑ n ∈ finiteSeedTwelveAfterTwiceSixtyPrimeOrders,
      gWith (fun E => ¬ Group.IsSolvable E) n) ≤ 188449180487884932697) :
    (∑ n ∈ finiteSeedTwelveAfterTwiceSixtyPrimeOrders, g n) ≤ 206578847810818493367 :=
  (sum_g_le_of_solvable_and_nonsolvable _ (finiteSeedTwelve_remaining_solvable_subtotal_le_of_subset hsub) h).trans_eq
    (by decide)

end Erdos1160

/--
info: 'Erdos1160.finiteSeedTwelve_sum_le_of_nonsolvable_complement_of_subset' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.finiteSeedTwelve_sum_le_of_nonsolvable_complement_of_subset
