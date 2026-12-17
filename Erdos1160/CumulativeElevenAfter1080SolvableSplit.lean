module

public import Erdos1160.CumulativeElevenOrderCover

/-!
# The nonsolvable subtotal at exponent eleven

Subtract the certified solvable contribution at the ten outstanding orders
from the upper-half allowance.
-/

@[expose] public section

open Finset

namespace Erdos1160

private theorem sum_le_of_split_subtotal (orders larger : Finset ℕ)
    (total left right : ℕ → ℕ) (leftCap rightCap cap : ℕ)
    (hsplit : ∀ n, total n = left n + right n) (hsub : orders ⊆ larger)
    (hleft : ∑ n ∈ larger, left n ≤ leftCap) (hright : ∑ n ∈ orders, right n ≤ rightCap)
    (hcap : leftCap + rightCap = cap) : ∑ n ∈ orders, total n ≤ cap := by
  calc
    _ = ∑ n ∈ orders, (left n + right n) := sum_congr rfl fun n _ => hsplit n
    _ = (∑ n ∈ orders, left n) + ∑ n ∈ orders, right n := sum_add_distrib
    _ ≤ cap := (Nat.add_le_add ((sum_le_sum_of_subset hsub).trans hleft) hright).trans_eq hcap

/-- The nonsolvable allowance suffices for the total count at the residual orders. -/
theorem finiteSeedEleven_sum_le_of_nonsolvable_after1080_subtotal
    (h : ∑ n ∈ finiteSeedElevenAfter1080Orders,
      gWith (fun G => ¬ Group.IsSolvable G) n ≤ 329323464145644) :
    ∑ n ∈ finiteSeedElevenAfter1080Orders, g n ≤ 376240727233404 :=
  sum_le_of_split_subtotal finiteSeedElevenAfter1080Orders refinedElevenSolvableOrders g
    (gWith (fun G => Group.IsSolvable G)) (gWith (fun G => ¬ Group.IsSolvable G))
    46917263087760 329323464145644 376240727233404 g_eq_solvable_add_nonsolvable
    finiteSeedElevenAfter1080Orders_subset_refinedElevenSolvableOrders
    cumulative_eleven_refined_solvable_subtotal_le h (by decide)

/-- The residual nonsolvable count suffices for the strict comparison at exponent eleven. -/
theorem cumulative_eleven_of_nonsolvable_after1080_subtotal
    (h : ∑ n ∈ finiteSeedElevenAfter1080Orders,
      gWith (fun G => ¬ Group.IsSolvable G) n ≤ 329323464145644) :
    ∑ n ∈ Ico 1 (2 ^ 11), g n < g (2 ^ 11) :=
  cumulative_eleven_of_finiteSeedEleven_after1080_count
    (finiteSeedEleven_sum_le_of_nonsolvable_after1080_subtotal h)

end Erdos1160

/-- info: 'Erdos1160.cumulative_eleven_of_nonsolvable_after1080_subtotal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.cumulative_eleven_of_nonsolvable_after1080_subtotal
