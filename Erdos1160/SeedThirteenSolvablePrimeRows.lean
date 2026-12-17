module

public import Erdos1160.Definitions
public import Mathlib.GroupTheory.Solvable
import all Erdos1160.SeedThirteenSolvableStep
import all Erdos1160.CumulativeElevenSolvableChiefFactorCounts
import all Erdos1160.CumulativeTwelveExpandedPrime
import Erdos1160.Order3968Count
import Erdos1160.OrderNineteenEightyFour
import Erdos1160.Order2187Count
import Erdos1160.OrderThousandFourHundredFiftyEight
import Erdos1160.OrderOneHundredSixtyTwoSharp
import Erdos1160.OrderFourHundredEightySixWeightedBound
import Erdos1160.LargePrimeFullIndexCaps

public section

open Finset

namespace Erdos1160.SeedThirteen

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private def quotientCap (q : ℕ) : ℕ :=
  if q = 162 then 960 else if q = 486 then 237032 else if q = 992 then 5985
  else if q = 1458 then 2679151395624 else if q = 1984 then 70488
  else if q = 2187 then 386732176451115705 else if q = 3968 then 145610523889777962
  else 47595033716

private def quotientAllowed (q : ℕ) : Prop :=
  q ∈ ({162, 486, 992, 1458, 1984, 2187, 3968} : Finset ℕ) ∨ (0 < q ∧ q < 1024 ∧ q ≠ 512)

private instance (q : ℕ) : Decidable (quotientAllowed q) := by unfold quotientAllowed; infer_instance

private theorem quotient_cap {q : ℕ} (hq : quotientAllowed q) : g q ≤ quotientCap q := by
  by_cases h : q ∈ ({162, 486, 992, 1458, 1984, 2187, 3968} : Finset ℕ)
  · simp only [mem_insert, mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact g_one_hundred_sixty_two_le_960
    · exact g_four_hundred_eighty_six_le_237032
    · exact g_nine_hundred_ninety_two_le
    · exact g_order1458_le
    · exact g_order1984_le
    · exact g_order2187_le
    · exact g_order3968_le
  · obtain ⟨hlo, hhi, hne⟩ := hq.resolve_left h
    simp only [mem_insert, mem_singleton, not_or] at h
    have he : quotientCap q = 47595033716 := by
      simp [quotientCap, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2]
    rw [he]
    exact g_le_exponent_ten_cap hlo hhi hne

private theorem prime_step {n : ℕ} (hn : 1 < n)
    (hh : ∀ d ∈ solvableChiefDivisors n, quotientAllowed (n / d)) :
    gWith (fun G => Group.IsSolvable G) n ≤ chiefStep quotientCap n :=
  solvable_le_chiefStep hn fun d hd => (solvable_le_all _).trans (quotient_cap (hh d hd))

theorem solvable_4374 : gWith (fun G => Group.IsSolvable G) 4374 ≤ 805693732956229019850793 := by
  exact (prime_step (n := 4374) (by decide) (by decide +kernel)).trans_eq (by decide +kernel)

theorem solvable_7936 : gWith (fun G => Group.IsSolvable G) 7936 ≤ 65056848189560361781721612 := by
  exact (prime_step (n := 7936) (by decide) (by decide +kernel)).trans_eq (by decide +kernel)

end Erdos1160.SeedThirteen
