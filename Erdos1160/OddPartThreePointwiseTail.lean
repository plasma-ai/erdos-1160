module

public import Erdos1160.HigmanSimsFinite8192Endpoint
public import Erdos1160.LargeOddPartPartition
public import Erdos1160.MixedOddThreeFixedSquareTail
public import Erdos1160.NormalPrimeTail
public import Erdos1160.NormalSylowTwoThreeTail

import Mathlib.Tactic.Ring

/-!
# The pointwise tail for orders with odd part three
-/

@[expose] public section

open Finset

namespace Erdos1160

private theorem g_three_mul_two_pow_le_of_powerUpperBound {M a : ℕ}
    (hpower : PowerUpperBound M 9) (hM : M ≤ a) (ha : 254 ≤ a) :
    g (3 * 2 ^ a) ≤ g (2 ^ (a + 2)) := by
  let P (G : FiniteGrp.{0}) := ¬ HasNormalPrime 3 G ∧ ¬ HasNormalSylowTwo G
  let S := (Ico 1 (2 ^ (a + 2))).filter (fun n => oddPart n = 3)
  have hodd : oddPart (3 * 2 ^ a) = 3 := by
    rw [mul_comm 3, oddPart, Nat.ordCompl_pow_mul_of_not_dvd a Nat.prime_two (by decide : ¬ 2 ∣ 3)]
  have hmem : 3 * 2 ^ a ∈ S := by
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.succ_le_of_lt (by positivity), ?_⟩, hodd⟩
    rw [pow_add, mul_comm 3]
    exact Nat.mul_lt_mul_of_pos_left (by decide) (Nat.two_pow_pos a)
  have hpoint (Q : FiniteGrp.{0} → Prop) :
      gWith Q (3 * 2 ^ a) ≤ ∑ n ∈ S, gWith Q n :=
    single_le_sum (fun _ _ => Nat.zero_le _) hmem
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hthree : 4 * gWith (HasNormalPrime 3) (3 * 2 ^ a) ≤ g (2 ^ (a + 2)) :=
    (Nat.mul_le_mul_left 4 (hpoint _)).trans
      (mul_sum_normal_prime_classes_le 3 (a + 2) 4 (by decide)
        hpower (by omega) (by omega)
        ((by decide : 2 * 4 * 9 * 9 ≤ 2 ^ 10).trans
          (Nat.pow_le_pow_right Nat.two_pos (by omega))))
  have htwo : 4 * gWith HasNormalSylowTwo (3 * 2 ^ a) ≤ g (2 ^ (a + 2)) :=
    (Nat.mul_le_mul_left 4 (hpoint _)).trans
      (mul_sum_normal_two_oddPart_three_le (L := 4) hpower
        (by omega) (by omega)
        (three_pow_budget_mono (k₀ := 24) (by omega) (by decide)))
  have hmixed : 4 * gWith P (3 * 2 ^ a) ≤ g (2 ^ (a + 2)) := by
    obtain ⟨n, rfl⟩ : ∃ n, a = n + 1 := ⟨a - 1, by omega⟩
    have hcount := weighted_mixed_odd_three_classes_le_of_powerUpperBound_of_core_exponent
      (n := n) hpower (by omega) hM
      ((by decide : 9 ≤ 2 ^ 4).trans (Nat.pow_le_pow_right Nat.two_pos (by omega)))
    have he : 3 * 2 ^ (n + 1) = 2 ^ n * 6 := by rw [pow_succ]; ring
    rw [he]
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right Nat.two_pos
      (by omega : 2 ≤ n - 1))).trans hcount
  have hsplit : g (3 * 2 ^ a) = gWith (HasNormalPrime 3) (3 * 2 ^ a) +
      gWith (fun G => ¬ HasNormalPrime 3 G) (3 * 2 ^ a) := by
    simpa only [hodd, Nat.prime_three, true_and] using g_eq_normal_odd_prime_add_other (3 * 2 ^ a)
  have hother : gWith (fun G => ¬ HasNormalPrime 3 G) (3 * 2 ^ a) ≤
      gWith HasNormalSylowTwo (3 * 2 ^ a) + gWith P (3 * 2 ^ a) := by
    simpa only [sum_singleton, P] using sum_nonnormal_three_classes_le_normal_two_add_neither {3 * 2 ^ a}
  omega

/-- From binary exponent 25018, the count at odd part three is at most
the count at the next power of two. -/
theorem g_three_mul_two_pow_le_of_25018_le {a : ℕ} (ha : 25018 ≤ a) :
    g (3 * 2 ^ a) ≤ g (2 ^ (a + 2)) :=
  g_three_mul_two_pow_le_of_powerUpperBound powerUpperBound_finite_6144_endpoint ha (by omega)

end Erdos1160

/-- info: 'Erdos1160.g_three_mul_two_pow_le_of_25018_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_three_mul_two_pow_le_of_25018_le
