module

public import Erdos1160.CumulativeThirteenAfterEvenNonsolvableBlock
public import Erdos1160.Order5376Count
public import Erdos1160.Order6912Count
import all Erdos1160.CumulativeThirteenAfterTransfer

public section

open Finset

namespace Erdos1160.SeedThirteen

private theorem charge_last_solvable_counts (s : Finset ℕ) (b : ℕ)
    (h : (∑ n ∈ s \ {5376, 6912}, gWith (fun G => Group.IsSolvable G) n) + b ≤
      1380473413443394407111524867) :
    (∑ n ∈ s, gWith (fun G => Group.IsSolvable G) n) + b ≤ 1417857962486003721049591598 := by
  let A : Finset ℕ := {5376, 6912}
  let cap (n : ℕ) := if n = 5376 then 225788756684675691315200 else 37158760285924638246751531
  have hrem := remove_bounded_orders s A (gWith (fun G => Group.IsSolvable G)) cap (by
    intro n hn
    have hn' : n = 5376 ∨ n = 6912 := by simpa only [A, mem_insert, mem_singleton] using hn
    rcases hn' with rfl | rfl
    · simpa only [cap, ite_true] using gWith_order5376_solvable_le
    · have hc : gWith (fun G => Group.IsSolvable G) 6912 ≤ g 6912 :=
        Set.ncard_le_ncard (Set.image_mono fun _ he => he.1) (classes_finite _)
      simpa only [cap, ite_eq_right (by decide : (6912 : ℕ) ≠ 5376)] using hc.trans g_order6912_le)
  have hcap : (∑ n ∈ A, cap n) = 37384549042609313938066731 := by decide +kernel
  rw [hcap] at hrem
  change (∑ n ∈ s \ A, gWith (fun G => Group.IsSolvable G) n) + b ≤ _ at h
  omega

/-- Charge orders 5376 and 6912 to the solvable subtotal at exponent thirteen. -/
theorem finiteCumulative_fourteen_of_after5376_and_6912
    (h : (∑ n ∈ (((((remainingSolvableOrders \ {6561}) \ {5120, 7168}) \ {6144}) \ {6400, 7680}) \ {4608}) \
        {5376, 6912}, gWith (fun G => Group.IsSolvable G) n) +
      (∑ n ∈ (remainingNonsolvableOrders.filter Even) \ evenNonsolvableBlock,
        gWith (fun G => ¬ Group.IsSolvable G) n) ≤ 1380473413443394407111524867) :
    FiniteCumulative 14 := by
  apply finiteCumulative_fourteen_of_after_evenNonsolvableBlock
  exact charge_last_solvable_counts _ _ h

end Erdos1160.SeedThirteen

/-- info: 'Erdos1160.SeedThirteen.finiteCumulative_fourteen_of_after5376_and_6912' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedThirteen.finiteCumulative_fourteen_of_after5376_and_6912
