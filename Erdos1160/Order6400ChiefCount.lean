module

public import Erdos1160.BinaryChiefFactorImage
import all Erdos1160.CumulativeElevenSolvableChiefFactorCounts
import Erdos1160.Order3200Count
import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.PrimeSquareAndFifteen
import Erdos1160.Order1600Count
import Erdos1160.OrderEightHundred
import Erdos1160.OrderFourHundredSharp
import Erdos1160.OrderTwoHundredSharp
import Erdos1160.OrderHundredSharp
import Erdos1160.OrderTwicePrimeSquare
import Erdos1160.CumulativeElevenHeavyEvenCounts
import Erdos1160.Order256RankBudget

public section

open Finset

namespace Erdos1160.SeedThirteen

private def excluded (d q : ℕ) : Prop := (d = 4 ∧ q = 1600) ∨ (d = 8 ∧ q = 800)

private instance (d q : ℕ) : Decidable (excluded d q) := inferInstanceAs
  (Decidable ((d = 4 ∧ q = 1600) ∨ (d = 8 ∧ q = 800)))

private def cost (d q : ℕ) : ℕ := if excluded d q then 0 else
  refinedChiefActionCount d q * d ^ (q.factorization d.minFac + 1).choose 2

private theorem cost_bound : ElementaryChiefFactorQuotientBounds (fun Q => Group.IsSolvable Q) cost := by
  intro p r q hp hr Q hQ hsolv
  by_cases he : excluded (p ^ r) q
  · rw [cost, ite_eq_left he]
    refine (Higman.gWith_le_of_order_cover (Q := fun _ => False) ?_).trans (by simp [gWith])
    rintro E _ ⟨S, hS⟩
    rcases he with ⟨hd, hq⟩ | ⟨hd, hq⟩
    · have hp2 : p = 2 := (hp.out.pow_minFac hr.ne').symm.trans (congrArg Nat.minFac hd)
      subst p
      have hr' : r = 2 := Nat.pow_right_injective Nat.prime_two.one_lt hd
      subst r
      exact not_irreducible_binary_of_gcd_dvd_two_pow (k := 1) (by decide) S.quotientAction
        (by rw [hQ, hq]; decide +kernel) hS
    · have hp2 : p = 2 := (hp.out.pow_minFac hr.ne').symm.trans (congrArg Nat.minFac hd)
      subst p
      have hr' : r = 3 := Nat.pow_right_injective Nat.prime_two.one_lt hd
      subst r
      exact not_irreducible_binary_of_gcd_dvd_two_pow (k := 3) (by decide) S.quotientAction
        (by rw [hQ, hq]; decide +kernel) hS
  · rw [cost, ite_eq_right he]
    exact refinedChiefFactorQuotientBounds _ _ _ hr Q hQ hsolv

private def cap : ℕ → ℕ
  | 3200 => 5041657684277760
  | 1600 => 2293624385024
  | 800 => 21781184
  | 400 => 124160
  | 200 => 768
  | 100 => 16
  | 50 => 5
  | 25 => 2
  | 1280 => 2809546419547
  | 256 => 1966301197
  | _ => 0

set_option maxRecDepth 4096 in
/-- At order 6400, chief factors of orders four and eight would have a
binary image on a binary space of dimension greater than one. -/
theorem solvable_6400 : gWith (fun G => Group.IsSolvable G) 6400 ≤ 1353414303767014025358642 := by
  let D : Finset ℕ := {2, 4, 8, 16, 32, 64, 128, 256, 5, 25}
  have hD : solvableChiefDivisors 6400 = D := by decide +kernel
  have hcap (d : ℕ) (hd : d ∈ D) : g (6400 / d) ≤ cap (6400 / d) := by
    simp only [D, mem_insert, mem_singleton] at hd
    rcases hd with h|h|h|h|h|h|h|h|h|h <;> subst d
    · exact g_order3200_le
    · exact g_order1600_le
    · exact g_eight_hundred_le_21781184
    · exact g_four_hundred_le_124160
    · exact g_two_hundred_le_768
    · exact g_hundred_le_sixteen
    · exact g_fifty_le_five
    · exact (g_prime_sq Nat.prime_five).le
    · exact order1280_count_le
    · exact order256_count_le_1966301197
  have h := gWith_solvable_le_sum_chief_factors_of_fixed_bounds cost cost_bound 6400 (by decide)
  rw [← solvableChiefDivisors_eq, hD] at h
  calc
    _ ≤ _ := h
    _ ≤ ∑ d ∈ D, cap (6400 / d) * cost d (6400 / d) := by
      refine sum_le_sum fun d hd => Nat.mul_le_mul_right _ ?_
      have hg : gWith (fun G => Group.IsSolvable G) (6400 / d) ≤ g (6400 / d) :=
        Set.ncard_le_ncard (Set.image_mono fun _ h => h.1) (classes_finite _)
      exact hg.trans (hcap d hd)
    _ = _ := by decide +kernel

end Erdos1160.SeedThirteen
