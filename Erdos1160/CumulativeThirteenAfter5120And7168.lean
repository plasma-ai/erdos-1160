module

public import Erdos1160.CumulativeThirteenAfter6561
public import Erdos1160.CumulativeThirteenAfterOddOrder
public import Erdos1160.Order5120Count
public import Erdos1160.Order7168Count
import all Erdos1160.CumulativeThirteenAfterTransfer

public section

open Finset

namespace Erdos1160.SeedThirteen

private theorem charge_binary_prime_rows (s : Finset ℕ) (b : ℕ)
    (h : (∑ n ∈ s \ {5120, 7168}, gWith (fun G => Group.IsSolvable G) n) + b ≤
      5722238252509232750850240760) :
    (∑ n ∈ s, gWith (fun G => Group.IsSolvable G) n) + b ≤ 5728810730542663950281765112 := by
  let A : Finset ℕ := {5120, 7168}
  let cap (n : ℕ) := if n = 5120 then 3824822854140189900537856 else 2747655179291009530986496
  have hrem := remove_bounded_orders s A (gWith (fun G => Group.IsSolvable G)) cap (by
    intro n hn
    have hn' : n = 5120 ∨ n = 7168 := by simpa only [A, mem_insert, mem_singleton] using hn
    rcases hn' with rfl | rfl
    · have hc : gWith (fun G => Group.IsSolvable G) 5120 ≤ g 5120 :=
        Set.ncard_le_ncard (Set.image_mono fun _ he => he.1) (classes_finite _)
      simpa only [cap, ite_true] using hc.trans order5120_le
    · simpa only [cap, ite_eq_right (by decide : (7168 : ℕ) ≠ 5120)] using order7168_solvable_count_le)
  have hcap : (∑ n ∈ A, cap n) = 6572478033431199431524352 := by decide +kernel
  rw [hcap] at hrem
  change (∑ n ∈ s \ A, gWith (fun G => Group.IsSolvable G) n) + b ≤ _ at h
  omega

/-- The exponent-thirteen comparison leaves six solvable orders and the even nonsolvable orders. -/
theorem finiteCumulative_fourteen_of_after5120_and_7168
    (h : (∑ n ∈ (remainingSolvableOrders \ {6561}) \ {5120, 7168}, gWith (fun G => Group.IsSolvable G) n) +
      (∑ n ∈ remainingNonsolvableOrders.filter Even, gWith (fun G => ¬ Group.IsSolvable G) n) ≤
      5722238252509232750850240760) : FiniteCumulative 14 := by
  apply finiteCumulative_fourteen_of_after6561
  apply add_sum_gWith_nonsolvable_le_of_filter_even remainingNonsolvableOrders
  exact charge_binary_prime_rows _ _ h

end Erdos1160.SeedThirteen

/-- info: 'Erdos1160.SeedThirteen.finiteCumulative_fourteen_of_after5120_and_7168' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedThirteen.finiteCumulative_fourteen_of_after5120_and_7168
