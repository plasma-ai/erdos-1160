module

public import Erdos1160.LargeOddPartPartition

/-!
# The normal prime Sylow contribution for odd parts 5, 7, 11 and 13

Combining the four fixed-prime estimates gives half of the small-prime
budget. The remaining half is available for groups with nonnormal odd
Sylow subgroup.
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- The normal prime Sylow classes fit half the small odd-prime budget. -/
theorem sixteen_mul_sum_normal_small_prime_classes_le {M C m : ℕ} (hpower : PowerUpperBound M C)
    (hm : 8 ≤ m) (hM : M ≤ m - 1) (hbudget : 128 * C * C ≤ 2 ^ (m - 1)) :
    16 * (∑ n ∈ Ico 1 (2 ^ m) with oddPart n ∈ ({5, 7, 11, 13} : Finset ℕ),
      gWith (fun G => (oddPart n).Prime ∧ HasNormalPrime (oddPart n) G) n) ≤ g (2 ^ m) := by
  have hprime (p : ℕ) (hp : p.Prime) (hpodd : p ≠ 2) :
      64 * (∑ n ∈ Ico 1 (2 ^ m) with oddPart n = p, gWith (HasNormalPrime p) n) ≤
        g (2 ^ m) := by
    let : Fact p.Prime := ⟨hp⟩
    exact mul_sum_normal_prime_classes_le p m 64 hpodd hpower hm hM hbudget
  have hsplit :
      (∑ n ∈ Ico 1 (2 ^ m) with oddPart n ∈ ({5, 7, 11, 13} : Finset ℕ),
        gWith (fun G => (oddPart n).Prime ∧ HasNormalPrime (oddPart n) G) n) =
      (∑ n ∈ Ico 1 (2 ^ m) with oddPart n = 5, gWith (HasNormalPrime 5) n) +
      (∑ n ∈ Ico 1 (2 ^ m) with oddPart n = 7, gWith (HasNormalPrime 7) n) +
      (∑ n ∈ Ico 1 (2 ^ m) with oddPart n = 11, gWith (HasNormalPrime 11) n) +
      (∑ n ∈ Ico 1 (2 ^ m) with oddPart n = 13, gWith (HasNormalPrime 13) n) := by
    simp only [sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro n _
    by_cases h5 : oddPart n = 5
    · simp [h5, (by decide : Nat.Prime 5)]
    by_cases h7 : oddPart n = 7
    · simp [h7, (by decide : Nat.Prime 7)]
    by_cases h11 : oddPart n = 11
    · simp [h11, (by decide : Nat.Prime 11)]
    by_cases h13 : oddPart n = 13
    · simp [h13, (by decide : Nat.Prime 13)]
    simp [h5, h7, h11, h13]
  rw [hsplit]
  have h5 := hprime 5 (by decide) (by decide)
  have h7 := hprime 7 (by decide) (by decide)
  have h11 := hprime 11 (by decide) (by decide)
  have h13 := hprime 13 (by decide) (by decide)
  omega

/-- A bound for the nonnormal odd Sylow classes completes the small-prime tail estimate. -/
theorem smallPrimeOddPartBound_of_nonnormal_small_primes {T M C : ℕ} (hpower : PowerUpperBound M C)
    (hremaining : ∀ m, T ≤ m →
      16 * (∑ n ∈ Ico 1 (2 ^ m) with oddPart n ∈ ({5, 7, 11, 13} : Finset ℕ),
        gWith (fun G => ¬ ((oddPart n).Prime ∧ HasNormalPrime (oddPart n) G)) n) ≤
          g (2 ^ m)) :
    SmallPrimeOddPartBound (max T (max 8 (max (M + 1) (Nat.log 2 (128 * C * C) + 2)))) := by
  intro m hm
  simp only [max_le_iff] at hm
  have hbudget : 128 * C * C ≤ 2 ^ (m - 1) :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (128 * C * C)).le.trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hnormal := sixteen_mul_sum_normal_small_prime_classes_le hpower hm.2.1
    (show M ≤ m - 1 by omega) hbudget
  have hsplit :
      (∑ n ∈ Ico 1 (2 ^ m) with oddPart n ∈ ({5, 7, 11, 13} : Finset ℕ), g n) =
      (∑ n ∈ Ico 1 (2 ^ m) with oddPart n ∈ ({5, 7, 11, 13} : Finset ℕ),
        gWith (fun G => (oddPart n).Prime ∧ HasNormalPrime (oddPart n) G) n) +
      (∑ n ∈ Ico 1 (2 ^ m) with oddPart n ∈ ({5, 7, 11, 13} : Finset ℕ),
        gWith (fun G => ¬ ((oddPart n).Prime ∧ HasNormalPrime (oddPart n) G)) n) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun n _ => g_eq_normal_odd_prime_add_other n
  rw [hsplit]
  have hnon := hremaining m hm.1
  omega

/-- info: 'Erdos1160.sixteen_mul_sum_normal_small_prime_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sixteen_mul_sum_normal_small_prime_classes_le

/-- info: 'Erdos1160.smallPrimeOddPartBound_of_nonnormal_small_primes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms smallPrimeOddPartBound_of_nonnormal_small_primes

end Erdos1160
