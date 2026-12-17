module

public import Erdos1160.JointFiniteSeedNonsolvableAfter2400And3300And3696
public import Erdos1160.Order2160NonsolvableCount
public import Erdos1160.Order2520NonsolvableResidual

import all Erdos1160.JointFiniteSeedNonsolvableAfter2080And2800And2808
import all Erdos1160.JointFiniteSeedNonsolvableAfter2100And2700
import all Erdos1160.JointFiniteSeedNonsolvableAfter2268
import all Erdos1160.JointFiniteSeedNonsolvableAfter2400And3300And3696
import all Erdos1160.JointFiniteSeedNonsolvableAfter2940
import all Erdos1160.JointFiniteSeedNonsolvableAfter3168
import all Erdos1160.JointFiniteSeedNonsolvableAfter3648
import all Erdos1160.JointFiniteSeedNonsolvableAfter3744
import all Erdos1160.JointFiniteSeedNonsolvableAfter3780
import all Erdos1160.JointFiniteSeedNonsolvableRemainingOrders

/-!
# The two permutation residuals in the exponent-twelve subtotal
-/

public section

open Finset

namespace Erdos1160

private def permutationOrders : Finset ℕ := {2160, 2520}

/-- The remaining orders other than the two rows with a separate permutation estimate. -/
def finiteSeedTwelveNonsolvableNonPermutationOrders : Finset ℕ :=
  finiteSeedTwelveNonsolvableAfter2400And3300And3696Orders \ permutationOrders

/-- The exponent-twelve comparison follows from the two permutation counts
and the nonsolvable subtotal over the other ten orders. -/
theorem finiteCumulative_thirteen_of_nonsolvable_permutation_residual
    (h : gWith HasOrder2160PermutationResidual 2160 + gWith Order2520SimpleWithoutIndexSeven 2520 +
      (∑ n ∈ finiteSeedTwelveNonsolvableNonPermutationOrders,
        gWith (fun G => ¬ Group.IsSolvable G) n) ≤ 175996862141166448569) : FiniteCumulative 13 := by
  apply finiteCumulative_thirteen_of_nonsolvable_after_orders2400_and_3300_and_3696
  have hsub : permutationOrders ⊆ finiteSeedTwelveNonsolvableAfter2400And3300And3696Orders := by
    decide +kernel
  have hrows : (∑ n ∈ permutationOrders, gWith (fun G => ¬ Group.IsSolvable G) n) ≤
      322815647752927 + gWith HasOrder2160PermutationResidual 2160 +
        gWith Order2520SimpleWithoutIndexSeven 2520 := by
    simp only [permutationOrders, sum_insert (by decide : 2160 ∉ ({2520} : Finset ℕ)), sum_singleton]
    have h2160 := gWith_order2160_nonsolvable_le_permutation_residual
    have h2520 := gWith_order2520_nonsolvable_le_simple_residual
    omega
  rw [← sum_sdiff hsub]
  change (∑ n ∈ finiteSeedTwelveNonsolvableNonPermutationOrders,
    gWith (fun G => ¬ Group.IsSolvable G) n) +
      (∑ n ∈ permutationOrders, gWith (fun G => ¬ Group.IsSolvable G) n) ≤ 175997184956814201496
  omega

end Erdos1160

/--
info: 'Erdos1160.finiteCumulative_thirteen_of_nonsolvable_permutation_residual' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.finiteCumulative_thirteen_of_nonsolvable_permutation_residual
