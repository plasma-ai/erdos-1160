module

public import Erdos1160.EventualOddTwentyOneRemainder
public import Erdos1160.RelativeSmallOddTail

import all Erdos1160.EventualOddTwentyOneRemainder

/-!
# Removing the relative small odd-part orders from the eventual remainder
-/

@[expose] public section

open Filter Finset

namespace Erdos1160

/-- The residual count excludes the orders handled by the relative small
odd-part estimate. -/
abbrev LargeOddPartRemainderAfterRelativeSmallOddPartAt (m : ℕ) : Prop :=
  LargeOddPartRemainderAfterPrimeFourthsAndTwentyOneWithAndAt
    HasNormalSylowTwoWithSolvableComplement RelativeSmallOddPartOrder m

/-- The narrowed large odd-part estimate above the stated cutoff. -/
def LargeOddPartRemainderAfterRelativeSmallOddPartBound (T : ℕ) : Prop :=
  ∀ m, T ≤ m → LargeOddPartRemainderAfterRelativeSmallOddPartAt m

/-- The relative small odd-part orders use the same per-order allowance as
the other counted families. -/
theorem large_odd_part_bound_at_of_remainder_after_relative_small_odd_part
    {M C m : ℕ} (hpower : PowerUpperBound M C) (hm : 2 ^ 31 ≤ m) (hM : 10 * M ≤ 7 * m)
    (hMrel : M ≤ 2 ^ 165) (hbudget : 2 * 64 * C ≤ 2 ^ m)
    (hother : LargeOddPartRemainderAfterRelativeSmallOddPartAt m) :
    4 * (∑ n ∈ Ico 1 (2 ^ m) with 17 ≤ oddPart n, g n) ≤ g (2 ^ m) := by
  have hm256 : 256 ≤ m := (by decide : 256 ≤ 2 ^ 31).trans hm
  have hbudget64 : 64 * C ≤ 2 ^ m :=
    (Nat.mul_le_mul_right C (by decide : 64 ≤ 2 * 64)).trans hbudget
  apply large_odd_part_bound_at_of_remainder_after_prime_fourths_and_twenty_one_with_and
    HasNormalSylowTwoWithSolvableComplement (fun _ _ h => h.to_solvable)
    RelativeSmallOddPartOrder hpower hm hM hbudget
    (mul_sum_large_normal_sylow_two_solvable_complement_classes_le hpower hm256 (by omega) (by omega))
    ?_ hother
  intro n hn hnm hregion
  have hcount : gWith (fun G => ¬ HasNormalSolvable (oddPart n) G ∧
      ¬ HasNormalSylowTwoWithNilpotentComplement (oddPart n) G) n ≤ g n :=
    Set.ncard_le_ncard (Set.image_mono fun _ h => h.1) (classes_finite n)
  exact (Nat.mul_le_mul_left _ hcount).trans
    (mul_relative_small_odd_order_count_le (L := 64) hpower hMrel
      (by omega : 7 ≤ m) hbudget64 (by omega : 0 < n) hnm hregion)

/-- The middle-rank count and the residual count give the strict cumulative
comparison above the common eventual cutoff. -/
theorem erdos_1160_sum_lt_of_middle_rank_and_remainder_after_relative_small_odd_part {T : ℕ}
    (hrank : NonabelianMiddleRankPowerBound 257 9)
    (hlarge : LargeOddPartRemainderAfterRelativeSmallOddPartBound T) :
    ∀ m, max (2 ^ 31) T ≤ m → ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) := by
  apply erdos_1160_sum_lt_of_middle_rank_and_large_odd_part_after_twenty_one hrank
  intro hpower m hm
  have hm31 := (le_max_left (2 ^ 31) T).trans hm
  have hbudget : 2 * 64 * 16 ≤ 2 ^ m :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 11 ≤ m)
  exact large_odd_part_bound_at_of_remainder_after_relative_small_odd_part
    hpower hm31 (by omega) (by decide : 257 ≤ 2 ^ 165) hbudget
    (hlarge m ((le_max_right (2 ^ 31) T).trans hm))

/-- The two narrowed residual counts give the eventual Erdős comparison. -/
theorem erdos_1160_variants_sum_of_middle_rank_and_remainder_after_relative_small_odd_part {T : ℕ}
    (hrank : NonabelianMiddleRankPowerBound 257 9)
    (hlarge : LargeOddPartRemainderAfterRelativeSmallOddPartBound T) :
    ∀ᶠ m : ℕ in atTop, ∑ n ∈ Ico 1 (2 ^ m), g n ≤ g (2 ^ m) :=
  eventually_atTop.2 ⟨max (2 ^ 31) T, fun m hm =>
    (erdos_1160_sum_lt_of_middle_rank_and_remainder_after_relative_small_odd_part hrank hlarge m hm).le⟩

end Erdos1160

/-- info: 'Erdos1160.erdos_1160_variants_sum_of_middle_rank_and_remainder_after_relative_small_odd_part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_variants_sum_of_middle_rank_and_remainder_after_relative_small_odd_part
