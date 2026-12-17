module

public import Erdos1160.CumulativeThirteenAfterTransfer
public import Erdos1160.FiniteOddOrderTheoremCount

public section

open Finset

namespace Erdos1160

/-- Removing odd orders preserves the nonsolvable subtotal over any finite set of orders. -/
theorem sum_gWith_nonsolvable_eq_sum_filter_even (s : Finset ℕ) :
    (∑ n ∈ s, gWith (fun G => ¬ Group.IsSolvable G) n) =
      ∑ n ∈ s.filter Even, gWith (fun G => ¬ Group.IsSolvable G) n := by
  symm
  apply sum_subset (filter_subset _ _)
  intro n hn h
  exact gWith_nonsolvable_eq_zero_of_odd_order
    (Nat.not_even_iff_odd.mp fun he => h (mem_filter.mpr ⟨hn, he⟩))

/-- An estimate using even nonsolvable orders has the same allowance before filtering. -/
theorem add_sum_gWith_nonsolvable_le_of_filter_even (s : Finset ℕ) (a cap : ℕ)
    (h : a + (∑ n ∈ s.filter Even, gWith (fun G => ¬ Group.IsSolvable G) n) ≤ cap) :
    a + (∑ n ∈ s, gWith (fun G => ¬ Group.IsSolvable G) n) ≤ cap := by
  rw [sum_gWith_nonsolvable_eq_sum_filter_even s]
  exact h

namespace SeedThirteen

/-- Odd orders contribute zero to the nonsolvable subtotal after the transfer reductions. -/
theorem finiteCumulative_fourteen_of_after_odd_order
    (h : (∑ n ∈ remainingSolvableOrders, gWith (fun G => Group.IsSolvable G) n) +
      (∑ n ∈ remainingNonsolvableOrders.filter Even, gWith (fun G => ¬ Group.IsSolvable G) n) ≤
      7561843592449194226941800892) : FiniteCumulative 14 :=
  finiteCumulative_fourteen_of_after_transfer
    (add_sum_gWith_nonsolvable_le_of_filter_even remainingNonsolvableOrders
      (∑ n ∈ remainingSolvableOrders, gWith (fun G => Group.IsSolvable G) n)
      7561843592449194226941800892 h)

end SeedThirteen

end Erdos1160
