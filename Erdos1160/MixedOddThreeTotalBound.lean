module

public import Erdos1160.LargeOddPartPartition
public import Erdos1160.MixedOddThreeFixedSquareEventual
public import Erdos1160.NormalPrimeTail
public import Erdos1160.NormalSylowTwoThreeTail

/-!
# Combining the three odd-part-three contributions
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- A mixed odd-part-three estimate combines with the normal Sylow
estimates to bound the entire odd-part-three count. -/
theorem oddPartThreeBound_of_mixed_count {M C T : ℕ} (hpower : PowerUpperBound M C)
    (hT : 8 ≤ T) (hM : M ≤ T - 1)
    (hsmall : Nat.log 2 (128 * C * C) + 2 ≤ T)
    (hthree : 32 * C * C * 3 ^ (T - 2) ≤ 4 ^ (T - 2))
    (hmixed : ∀ m, T ≤ m → 32 * (∑ n ∈ Ico 1 (2 ^ m) with oddPart n = 3,
      gWith (fun G => ¬ HasNormalPrime 3 G ∧ ¬ HasNormalSylowTwo G) n) ≤ g (2 ^ m)) :
    OddPartThreeBound T := by
  intro m hm
  have hsmall' : 128 * C * C ≤ 2 ^ (m - 1) :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (128 * C * C)).le.trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hbudget : 2 * 16 * C * C ≤ 2 ^ (m - 1) := calc
    _ ≤ 128 * C * C := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
    _ ≤ _ := hsmall'
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hnormal :=
    mul_sum_normal_prime_classes_le 3 m 16 (by decide) hpower (by omega) (by omega) hbudget
  have hsplit (n : ℕ) (hn : oddPart n = 3) :
      g n = gWith (HasNormalPrime 3) n + gWith (fun G => ¬ HasNormalPrime 3 G) n := by
    simpa only [hn, Nat.prime_three, true_and] using g_eq_normal_odd_prime_add_other n
  rw [show ∑ n ∈ Ico 1 (2 ^ m) with oddPart n = 3, g n =
      ∑ n ∈ Ico 1 (2 ^ m) with oddPart n = 3,
        (gWith (HasNormalPrime 3) n + gWith (fun G => ¬ HasNormalPrime 3 G) n) from
    sum_congr rfl (fun n hn => hsplit n (mem_filter.mp hn).2), sum_add_distrib]
  have hother := nonnormal_three_bound_of_both_nonnormal hpower hT hM hthree hmixed m hm
  omega

set_option exponentiation.threshold 257 in
/-- The full odd-part-three bound holds from exponent 262 for effective
2-group constants at most 16 and starting exponents at most 257. -/
theorem oddPartThreeBound_from_262_of_powerUpperBound {M C : ℕ}
    (hpower : PowerUpperBound M C) (hM : M ≤ 257) (hC : C ≤ 16) : OddPartThreeBound 262 := by
  have hCpow : C ≤ 2 ^ 257 :=
    (show C ≤ 2 ^ 4 from hC).trans (Nat.pow_le_pow_right (by decide : (0 : ℕ) < 2) (by decide : 4 ≤ 257))
  have hconst : 128 * C * C ≤ 128 * 16 * 16 :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 128 hC) hC
  have hsmall : Nat.log 2 (128 * C * C) + 2 ≤ 262 :=
    (Nat.add_le_add_right (Nat.log_mono_right hconst) 2).trans (by decide)
  have hthree32 : 32 * C * C * 3 ^ 32 ≤ 4 ^ 32 :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left 32 hC) hC)).trans (by decide)
  have hthree : 32 * C * C * 3 ^ (262 - 2) ≤ 4 ^ (262 - 2) :=
    three_pow_budget_mono (k₀ := 32) (by decide) hthree32
  refine oddPartThreeBound_of_mixed_count hpower (by decide) (by omega) hsmall hthree (fun m hm => ?_)
  exact (Nat.mul_le_mul_right _ (by decide : 32 ≤ 64)).trans
    (mixed_odd_three_bound_from_262_of_constant_le hpower hM hCpow hm)

end Erdos1160

/-- info: 'Erdos1160.oddPartThreeBound_from_262_of_powerUpperBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.oddPartThreeBound_from_262_of_powerUpperBound
