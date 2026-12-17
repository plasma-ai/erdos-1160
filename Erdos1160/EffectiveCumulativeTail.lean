module

public import Erdos1160.EffectivePointwiseTail
public import Erdos1160.SmallOddPartSumJoin

/-! # An explicit cutoff for the strict cumulative comparison -/

public section

set_option autoImplicit false

open Finset

namespace Erdos1160

/-- The radical-free census implies the strict cumulative comparison at
every exponent from `2^97`. -/
theorem sum_lt_g_two_pow_of_radical_free_census_of_two_pow_ninety_seven_le
    (hcensus : RadicalFreeGroupCountBound) {m : ℕ} (hm : 2 ^ 97 ≤ m) :
    ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) := by
  let S := (Ico 1 (2 ^ m)).filter (fun n => 33 ≤ oddPart n)
  have hcard : S.card ≤ 2 ^ m := (card_filter_le _ _).trans
    (by rw [Nat.card_Ico]; exact Nat.sub_le _ _)
  apply erdos_1160_sum_lt_of_oddPart_ge_thirty_three ((by decide : 35740 ≤ 2 ^ 97).trans hm)
  apply Nat.le_of_mul_le_mul_left (c := 2 ^ m) _ (Nat.two_pow_pos m)
  calc
    2 ^ m * (16 * ∑ n ∈ S, g n) = ∑ n ∈ S, 16 * 2 ^ m * g n := by rw [← mul_sum]; ring
    _ ≤ ∑ _ ∈ S, g (2 ^ m) := by
      apply sum_le_sum
      intro n hn
      obtain ⟨hI, hq⟩ := mem_filter.mp hn
      obtain ⟨hpos, hlt⟩ := mem_Ico.mp hI
      exact weighted_g_le_g_two_pow_of_radical_free_census hcensus (by omega) hlt hm hq
    _ = S.card * g (2 ^ m) := by simp
    _ ≤ 2 ^ m * g (2 ^ m) := Nat.mul_le_mul_right _ hcard

end Erdos1160

/-- info: 'Erdos1160.sum_lt_g_two_pow_of_radical_free_census_of_two_pow_ninety_seven_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.sum_lt_g_two_pow_of_radical_free_census_of_two_pow_ninety_seven_le
