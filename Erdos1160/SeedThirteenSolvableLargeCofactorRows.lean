module

public import Erdos1160.Definitions
public import Mathlib.GroupTheory.Solvable
import all Erdos1160.SeedThirteenSolvableStep
import all Erdos1160.CumulativeElevenSolvableChiefFactorCounts
import all Erdos1160.CumulativeTwelveExpandedPrime
import all Erdos1160.CumulativeTwelveRemainingSolvableSubtotal
import Erdos1160.Order1152Count
import Erdos1160.OrderOneThousandFiveHundredSixtyEight
import Erdos1160.Order1920Count
import Erdos1160.Order2688Count
import Erdos1160.Order3136Count

public section

open Finset

namespace Erdos1160.SeedThirteen

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private def largeCofactors : Finset ℕ :=
  {1152, 1440, 1568, 1920, 2016, 2688, 2880, 3136, 4032}

private def largeCofactorCap (q : ℕ) : ℕ :=
  if q < 1024 then 47595033716 else
  match q with
  | 1152 => 12711350332128
  | 1440 | 2016 => 46917263087760
  | 1568 => 476711488
  | 1920 => 37979840541296
  | 2688 => 64664738052206876735
  | 2880 | 4032 => 18129667322933560670
  | 3136 => 24183140566512482
  | _ => 0

private abbrev cofactorCovered (q : ℕ) :=
  (0 < q ∧ q < 1024 ∧ q ≠ 512) ∨ q ∈ largeCofactors

private theorem eleven_bound {q : ℕ} (h : q ∈ refinedElevenSolvableOrders) :
    gWith (fun G => Group.IsSolvable G) q ≤ 46917263087760 :=
  (single_le_sum (f := fun n => gWith (fun G => Group.IsSolvable G) n)
    (fun _ _ => Nat.zero_le _) h).trans cumulative_eleven_refined_solvable_subtotal_le

private theorem twelve_bound {q : ℕ} (h : q ∈ cumulativeTwelveRemainingOrderTable) :
    gWith (fun G => Group.IsSolvable G) q ≤ 18129667322933560670 :=
  (single_le_sum (f := fun n => gWith (fun G => Group.IsSolvable G) n)
    (fun _ _ => Nat.zero_le _) h).trans cumulative_twelve_remaining_order_table_solvable_subtotal_le

private theorem cofactor_bound {q : ℕ} (hc : cofactorCovered q) :
    gWith (fun G => Group.IsSolvable G) q ≤ largeCofactorCap q := by
  rcases hc with ⟨hlo, hhi, hne⟩ | h
  · unfold largeCofactorCap
    rw [ite_eq_left hhi]
    exact (solvable_le_all _).trans (g_le_exponent_ten_cap hlo hhi hne)
  · simp only [largeCofactors, mem_insert, mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (solvable_le_all _).trans g_order1152_le
    · exact eleven_bound (by decide +kernel)
    · exact (solvable_le_all _).trans g_one_thousand_five_hundred_sixty_eight_le
    · exact (solvable_le_all _).trans g_order1920_le
    · exact eleven_bound (by decide +kernel)
    · exact (solvable_le_all _).trans order2688_le
    · exact twelve_bound (by decide +kernel)
    · exact (solvable_le_all _).trans g_order3136_le
    · exact twelve_bound (by decide +kernel)

private theorem cofactor_step {n : ℕ} (hn : 1 < n)
    (hh : ∀ d ∈ solvableChiefDivisors n, cofactorCovered (n / d)) :
    gWith (fun G => Group.IsSolvable G) n ≤ chiefStep largeCofactorCap n :=
  solvable_le_chiefStep hn fun d hd => cofactor_bound (hh d hd)

private theorem cost_5760 : chiefStep largeCofactorCap 5760 = 110600671109363990421570660 := by decide +kernel

theorem solvable_5760 : gWith (fun G => Group.IsSolvable G) 5760 ≤ 200568238639883612974029137 := by
  have h := cofactor_step (n := 5760) (by decide) (by decide +kernel)
  rw [cost_5760] at h
  exact h.trans (by decide)

private theorem cost_6272 : chiefStep largeCofactorCap 6272 = 91897795276047531038772 := by decide +kernel

theorem solvable_6272 : gWith (fun G => Group.IsSolvable G) 6272 ≤ 5075970430004322927088274 := by
  have h := cofactor_step (n := 6272) (by decide) (by decide +kernel)
  rw [cost_6272] at h
  exact h.trans (by decide)

private theorem cost_8064 : chiefStep largeCofactorCap 8064 = 139657503551996376472335116 := by decide +kernel

theorem solvable_8064 : gWith (fun G => Group.IsSolvable G) 8064 ≤ 235470292758703813726112137 := by
  have h := cofactor_step (n := 8064) (by decide) (by decide +kernel)
  rw [cost_8064] at h
  exact h.trans (by decide)

end Erdos1160.SeedThirteen
