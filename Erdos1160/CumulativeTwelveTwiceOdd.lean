module

public import Erdos1160.CumulativeElevenTwiceOdd

import all Erdos1160.CumulativeElevenFullIndexCounts
import all Erdos1160.CumulativeElevenNormalPrimePower
import all Erdos1160.CumulativeElevenPrimeTransfer
import all Erdos1160.CumulativeTenPrimeTransfer
import Erdos1160.OrderEightyOneCount
import Erdos1160.OrderFifteenSeventyFive
import Erdos1160.OrderFortyFive
import Erdos1160.OrderOneFortySevenSharp
import Erdos1160.OrderOneThousandFiftyThree
import Erdos1160.OrderTwoHundredFortyThreeInversion
import Erdos1160.OrderTwoThousandTwentyFive
import Erdos1160.PrimeSquareAndFifteen
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Eighteen twice-odd orders in the exponent-twelve sum

Each row records the odd kernel order, its class count bound, and the
bound for a Sylow two subgroup of its automorphism group.
-/

@[expose] public section

open Finset

namespace Erdos1160

private structure TwiceOddRow where
  kernelOrder : ℕ
  kernelCap : ℕ
  actionCap : ℕ

private def twiceOddRow : Fin 18 → TwiceOddRow :=
  ![⟨1053, 6457009365, 2048⟩, ⟨1125, 2340, 2048⟩, ⟨1183, 14, 64⟩,
    ⟨1215, 80475, 4096⟩, ⟨1287, 1782, 128⟩, ⟨1305, 90, 256⟩,
    ⟨1365, 1575, 64⟩, ⟨1377, 1215, 8192⟩, ⟨1463, 2299, 8⟩,
    ⟨1485, 58320, 256⟩, ⟨1575, 8100, 1024⟩, ⟨1683, 1782, 512⟩,
    ⟨1701, 561330, 2048⟩, ⟨1755, 50895, 512⟩, ⟨1785, 24066, 256⟩,
    ⟨1875, 87890625, 4096⟩, ⟨1911, 1470, 256⟩, ⟨2025, 3180, 16384⟩]

private theorem twiceOdd_splitRow_le (i : Fin splitRows.size) {k b : ℕ}
    (hk : splitRowOrder splitRows[i] = k) (hb : splitRowBound splitRows[i] = b) : g k ≤ b := by
  rw [← hk, ← hb]
  exact g_splitRow_le i

private theorem twiceOddRow_kernel_le (i : Fin 18) :
    g (twiceOddRow i).kernelOrder ≤ (twiceOddRow i).kernelCap := by
  have h99 : g 99 ≤ 18 := g_bound_of_prime_cofactor (p := 11) (m := 9) (C := 2)
    (by decide) (by decide) (by decide) (by decide +kernel) g_nine.le
  have h209 : g 209 ≤ 11 := g_bound_of_prime_cofactor (p := 19) (m := 11) (C := 1)
    (by decide) (by decide) (by decide) (by decide +kernel) (g_prime (by decide : Nat.Prime 11)).le
  fin_cases i
  · exact g_one_thousand_fifty_three_le
  · change g 1125 ≤ 2340
    exact twiceOdd_splitRow_le ⟨4, by decide +kernel⟩ (by decide +kernel) (by decide +kernel)
  · change g 1183 ≤ 14
    exact twiceOdd_splitRow_le ⟨6, by decide +kernel⟩ (by decide +kernel) (by decide +kernel)
  · change g 1215 ≤ 80475
    exact twiceOdd_splitRow_le ⟨7, by decide +kernel⟩ (by decide +kernel) (by decide +kernel)
  · exact g_bound_of_prime_cofactor (p := 13) (m := 99) (C := 18)
      (by decide) (by decide) (by decide) (by decide +kernel) h99
  · exact g_bound_of_prime_cofactor (p := 29) (m := 45) (C := 2)
      (by decide) (by decide) (by decide) (by decide +kernel) g_forty_five_le_two
  · exact group_count_le 1365 (by decide +kernel)
  · exact g_bound_of_prime_cofactor (p := 17) (m := 81) (C := 15)
      (by decide) (by decide) (by decide) (by decide +kernel) g_eighty_one_le_15
  · exact g_bound_of_prime_cofactor (p := 7) (m := 209) (C := 11)
      (by decide) (by decide) (by decide) (by decide +kernel) h209
  · exact g_1485_le
  · exact g_fifteen_seventy_five_le
  · exact g_bound_of_prime_cofactor (p := 17) (m := 99) (C := 18)
      (by decide) (by decide) (by decide) (by decide +kernel) h99
  · exact g_bound_of_prime_cofactor (p := 7) (m := 243) (C := 2310)
      (by decide) (by decide) (by decide) (by decide +kernel) g_order243_le_2310
  · exact group_count_le 1755 (by decide +kernel)
  · exact g_1785_le
  · change g 1875 ≤ 87890625
    exact twiceOdd_splitRow_le ⟨22, by decide +kernel⟩ (by decide +kernel) (by decide +kernel)
  · exact g_bound_of_prime_cofactor (p := 13) (m := 147) (C := 10)
      (by decide) (by decide) (by decide) (by decide +kernel) g_one_hundred_forty_seven_le_ten
  · exact g_order2025_le_mul_order81.trans (Nat.mul_le_mul_left 212 g_eighty_one_le_15)

private theorem twiceOddRow_action_caps (i : Fin 18) :
    let k := (twiceOddRow i).kernelOrder
    let B := (twiceOddRow i).actionCap
    ¬ 2 ∣ k ∧ 0 < B ∧ (∏ q ∈ k.primeFactors, sylowLinearBound 2 q (k.factorization q)) ≤ B := by
  fin_cases i <;> decide +kernel

private def twiceOddRowOrder (i : Fin 18) : ℕ := 2 * (twiceOddRow i).kernelOrder

private theorem twiceOddRow_le (i : Fin 18) :
    g (twiceOddRowOrder i) ≤ (twiceOddRow i).kernelCap * (twiceOddRow i).actionCap := by
  obtain ⟨hodd, hpos, hcap⟩ := twiceOddRow_action_caps i
  exact (g_two_mul_odd_le_of_linear_caps hodd hpos hcap).trans
    (Nat.mul_le_mul_right _ (twiceOddRow_kernel_le i))

/-- The eighteen twice-odd orders counted from their odd kernels. -/
noncomputable def cumulativeTwelveTwiceOddOrders : Finset ℕ :=
  {2106, 2250, 2366, 2430, 2574, 2610, 2730, 2754, 2926, 2970, 3150, 3366, 3402, 3510,
    3570, 3750, 3822, 4050}

/-- These eighteen orders contribute at most 13,585,558,359,064 classes. -/
theorem cumulative_twelve_twice_odd_subtotal_le :
    (∑ n ∈ cumulativeTwelveTwiceOddOrders, g n) ≤ 13585558359064 := by
  have hinj : ∀ i j : Fin 18, twiceOddRowOrder i = twiceOddRowOrder j → i = j := by
    decide +kernel
  have hsum : (∑ i : Fin 18, (twiceOddRow i).kernelCap * (twiceOddRow i).actionCap) =
      13585558359064 := by decide +kernel
  have horders : cumulativeTwelveTwiceOddOrders = univ.image twiceOddRowOrder := by decide +kernel
  rw [horders, sum_image (fun _ _ _ _ h => hinj _ _ h)]
  exact (sum_le_sum fun i _ => twiceOddRow_le i).trans_eq hsum

end Erdos1160

/-- info: 'Erdos1160.cumulative_twelve_twice_odd_subtotal_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.cumulative_twelve_twice_odd_subtotal_le
