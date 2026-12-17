module

public import Erdos1160.SolvableLargeOddPartTail
import all Erdos1160.SolvableLargeOddPartTail

/-!
# The solvable large odd-part count at the strict cutoff
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- The wider light range and the narrower heavy range give a weighted
count of the solvable classes at the strict finite-to-tail join. -/
theorem mul_sum_large_odd_part_solvable_le_at_strict_cutoff {M C m : ℕ}
    (hpower : PowerUpperBound M C) (hm : 256 ≤ m) (hM : M ≤ 184)
    (hbudget : 128 * C ≤ 2 ^ m) :
    64 * (∑ n ∈ Ico 1 (2 ^ m) with 33 ≤ oddPart n,
      gWith (fun G => Group.IsSolvable G) n) ≤ g (2 ^ m) := by
  refine mul_sum_large_odd_part_solvable_of_dyadic_split (fun a => 7 * a ≤ 5 * m) ?_ ?_
  · have hlight := mul_sum_binary_light_le_of_chiefFactorEnvelope_wide hm
      (fun n => 2 * gWith (fun G => Group.IsSolvable G) n) (fun n hn _ hq _ => by
        have hqn : oddPart n ≤ n := Nat.ordCompl_le n 2
        exact (Nat.mul_le_mul_left _ (gWith_solvable_le_chiefFactorEnvelope n hn)).trans
          (Nat.mul_le_mul_right _ (by omega : 2 ≤ n)))
    rw [← mul_sum, ← Nat.mul_assoc, show (64 : ℕ) * 2 = 128 by decide] at hlight
    exact hlight
  · intro a q t hat ht hq hqt hheavy
    have ha : 183 ≤ a := by omega
    exact mul_solvable_core_binary_heavy_order_count_le_of_five_mul_le
      hpower (by omega) ha ht (by omega) hq hqt (by rwa [hat])

end Erdos1160

/-- info: 'Erdos1160.mul_sum_large_odd_part_solvable_le_at_strict_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_sum_large_odd_part_solvable_le_at_strict_cutoff
