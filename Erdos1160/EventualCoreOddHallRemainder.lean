module

public import Erdos1160.CoreOddHallTail
public import Erdos1160.EventualRelativeSmallOddRemainder

import all Erdos1160.EventualOddTwentyOneRemainder

/-!
# Removing the binary-core quotient Hall classes from the eventual remainder
-/

@[expose] public section

open Filter Finset

namespace Erdos1160

/-- A normal Sylow two subgroup with solvable odd complement, or a normal
solvable odd Hall subgroup in the binary-core quotient when the odd part
is at least thirty-three. -/
def HasNormalSylowTwoWithSolvableComplementOrCoreOddHall (q : ℕ) (G : FiniteGrp.{0}) : Prop :=
  HasNormalSylowTwoWithSolvableComplement q G ∨
    (33 ≤ q ∧ HasNormalSolvableHallInBinaryCoreQuotient q G)

/-- The two class families together fit the existing factor-thirty-two
allowance for the normal Sylow two contribution. -/
theorem mul_sum_large_solvable_complement_or_core_odd_hall_classes_le
    {M C m : ℕ} (hpower : PowerUpperBound M C) (hm : 336 ≤ m) (hM : 3 * M ≤ m)
    (hbudget : 64 * C ≤ 2 ^ m) :
    32 * (∑ n ∈ Ico 1 (2 ^ m) with 17 ≤ oddPart n,
      gWith (HasNormalSylowTwoWithSolvableComplementOrCoreOddHall (oddPart n)) n) ≤ g (2 ^ m) := by
  classical
  let S := (Ico 1 (2 ^ m)).filter fun n => 17 ≤ oddPart n
  let T := (Ico 1 (2 ^ m)).filter fun n => 33 ≤ oddPart n
  let A (n : ℕ) := gWith (HasNormalSylowTwoWithSolvableComplement (oddPart n)) n
  let B (n : ℕ) := gWith (HasNormalSolvableHallInBinaryCoreQuotient (oddPart n)) n
  let U (n : ℕ) := gWith (HasNormalSylowTwoWithSolvableComplementOrCoreOddHall (oddPart n)) n
  have hcount (n : ℕ) : U n ≤ A n + (if 33 ≤ oddPart n then B n else 0) := by
    by_cases hn : 33 ≤ oddPart n
    · rw [ite_eq_left hn]
      have hsub : classesWith (HasNormalSylowTwoWithSolvableComplementOrCoreOddHall (oddPart n)) n ⊆
          classesWith (HasNormalSylowTwoWithSolvableComplement (oddPart n)) n ∪
            classesWith (HasNormalSolvableHallInBinaryCoreQuotient (oddPart n)) n := by
        rintro _ ⟨G, ⟨hG, h⟩, rfl⟩
        change HasNormalSylowTwoWithSolvableComplement (oddPart n) G ∨
            (33 ≤ oddPart n ∧ HasNormalSolvableHallInBinaryCoreQuotient (oddPart n) G) at h
        rcases h with h | h
        · exact Or.inl ⟨G, ⟨hG, h⟩, rfl⟩
        · exact Or.inr ⟨G, ⟨hG, h.2⟩, rfl⟩
      exact (Set.ncard_le_ncard hsub ((classesWith_finite _ n).union
        (classesWith_finite _ n))).trans (Set.ncard_union_le _ _)
    · rw [ite_eq_right hn, Nat.add_zero]
      apply Set.ncard_le_ncard _ (classesWith_finite _ n)
      apply Set.image_mono
      rintro G ⟨hG, h⟩
      change HasNormalSylowTwoWithSolvableComplement (oddPart n) G ∨
          (33 ≤ oddPart n ∧ HasNormalSolvableHallInBinaryCoreQuotient (oddPart n) G) at h
      rcases h with h | h
      · exact ⟨hG, h⟩
      · exact (hn h.1).elim
  have hfilter : S.filter (fun n => 33 ≤ oddPart n) = T := by
    ext n
    simp only [S, T, mem_filter]
    constructor
    · rintro ⟨⟨hn, _⟩, hq⟩
      exact ⟨hn, hq⟩
    · rintro ⟨hn, hq⟩
      exact ⟨⟨hn, by omega⟩, hq⟩
  have hsum : (∑ n ∈ S, U n) ≤ (∑ n ∈ S, A n) + (∑ n ∈ T, B n) := by
    calc
      _ ≤ ∑ n ∈ S, (A n + (if 33 ≤ oddPart n then B n else 0)) :=
        sum_le_sum fun n _ => hcount n
      _ = _ := by rw [sum_add_distrib, ← sum_filter, hfilter]
  have hA : 64 * (∑ n ∈ S, A n) ≤ g (2 ^ m) :=
    mul_sum_large_normal_sylow_two_solvable_complement_classes_le (L := 64)
      hpower (by omega) (by omega) hbudget
  have hB : 64 * (∑ n ∈ T, B n) ≤ g (2 ^ m) :=
    mul_sum_core_odd_hall_classes_le (L := 64) hpower hm hM hbudget
  have hcombined := Nat.mul_le_mul_left 32 hsum
  rw [Nat.mul_add] at hcombined
  change 32 * (∑ n ∈ S, U n) ≤ g (2 ^ m)
  omega

/-- The residual count also excludes the binary-core quotient Hall classes
at odd parts at least thirty-three. -/
abbrev LargeOddPartRemainderAfterCoreOddHallAt (m : ℕ) : Prop :=
  LargeOddPartRemainderAfterPrimeFourthsAndTwentyOneWithAndAt
    HasNormalSylowTwoWithSolvableComplementOrCoreOddHall RelativeSmallOddPartOrder m

/-- The narrowed large odd-part estimate above the stated cutoff. -/
def LargeOddPartRemainderAfterCoreOddHallBound (T : ℕ) : Prop :=
  ∀ m, T ≤ m → LargeOddPartRemainderAfterCoreOddHallAt m

/-- The combined class estimate and the same covered-order count give the
large odd-part comparison. -/
theorem large_odd_part_bound_at_of_remainder_after_core_odd_hall
    {M C m : ℕ} (hpower : PowerUpperBound M C) (hm : 2 ^ 31 ≤ m) (hM : 3 * M ≤ m)
    (hMrel : M ≤ 2 ^ 165) (hbudget : 2 * 64 * C ≤ 2 ^ m)
    (hother : LargeOddPartRemainderAfterCoreOddHallAt m) :
    4 * (∑ n ∈ Ico 1 (2 ^ m) with 17 ≤ oddPart n, g n) ≤ g (2 ^ m) := by
  have hm336 : 336 ≤ m := (by decide : 336 ≤ 2 ^ 31).trans hm
  have hbudget64 : 64 * C ≤ 2 ^ m :=
    (Nat.mul_le_mul_right C (by decide : 64 ≤ 2 * 64)).trans hbudget
  apply large_odd_part_bound_at_of_remainder_after_prime_fourths_and_twenty_one_with_and
    HasNormalSylowTwoWithSolvableComplementOrCoreOddHall (fun _ _ h => Or.inl h.to_solvable)
    RelativeSmallOddPartOrder hpower hm (by omega) hbudget
    (mul_sum_large_solvable_complement_or_core_odd_hall_classes_le hpower hm336 hM hbudget64)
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
theorem erdos_1160_sum_lt_of_middle_rank_and_remainder_after_core_odd_hall {T : ℕ}
    (hrank : NonabelianMiddleRankPowerBound 257 9)
    (hlarge : LargeOddPartRemainderAfterCoreOddHallBound T) :
    ∀ m, max (2 ^ 31) T ≤ m → ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) := by
  apply erdos_1160_sum_lt_of_middle_rank_and_large_odd_part_after_twenty_one hrank
  intro hpower m hm
  have hm31 := (le_max_left (2 ^ 31) T).trans hm
  have hbudget : 2 * 64 * 16 ≤ 2 ^ m :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 11 ≤ m)
  exact large_odd_part_bound_at_of_remainder_after_core_odd_hall
    hpower hm31 (by omega) (by decide : 257 ≤ 2 ^ 165) hbudget
    (hlarge m ((le_max_right (2 ^ 31) T).trans hm))

/-- The two narrowed residual counts give the eventual Erdős comparison. -/
theorem erdos_1160_variants_sum_of_middle_rank_and_remainder_after_core_odd_hall {T : ℕ}
    (hrank : NonabelianMiddleRankPowerBound 257 9)
    (hlarge : LargeOddPartRemainderAfterCoreOddHallBound T) :
    ∀ᶠ m : ℕ in atTop, ∑ n ∈ Ico 1 (2 ^ m), g n ≤ g (2 ^ m) :=
  eventually_atTop.2 ⟨max (2 ^ 31) T, fun m hm =>
    (erdos_1160_sum_lt_of_middle_rank_and_remainder_after_core_odd_hall hrank hlarge m hm).le⟩

end Erdos1160

/-- info: 'Erdos1160.erdos_1160_variants_sum_of_middle_rank_and_remainder_after_core_odd_hall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_variants_sum_of_middle_rank_and_remainder_after_core_odd_hall
