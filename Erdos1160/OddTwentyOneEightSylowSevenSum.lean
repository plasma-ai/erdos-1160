module

public import Erdos1160.OddParts
public import Erdos1160.OddTwentyOneEightSylowSevenCount

import Mathlib.Tactic.Ring

/-!
# The dyadic sum of the counted odd-part-twenty-one classes
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- Orders of odd part twenty-one below `2 ^ m` have distinct binary
exponents less than `m`. This pays for both quotient sizes from the
same allowance. -/
theorem mul_sum_odd_twenty_one_eight_sylow_seven_core_count_le {M C m : ℕ}
    (hpower : PowerUpperBound M C) (hm : 256 ≤ m) (hM : 10 * M ≤ 7 * m)
    (hbudget : 64 * C ≤ 2 ^ m) :
    64 * (∑ n ∈ Ico 1 (2 ^ m) with oddPart n = 21,
      gWith HasNonsolvableBinaryCoreQuotientWithEightSylowSeven n) ≤ g (2 ^ m) := by
  let O := (Ico 1 (2 ^ m)).filter fun n => oddPart n = 21
  have hord (n : O) : 2 ^ n.val.factorization 2 * 21 = n.val :=
    (mem_filter.mp n.property).2 ▸ two_pow_mul_oddPart n.val
  let f (n : O) : Fin m := ⟨n.val.factorization 2, by
    have hn : n.val < 2 ^ m := (mem_Ico.mp (mem_filter.mp n.property).1).2
    have hle : 2 ^ n.val.factorization 2 ≤ n.val := calc
      _ ≤ 2 ^ n.val.factorization 2 * 21 := Nat.le_mul_of_pos_right _ (by decide)
      _ = _ := hord n
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hle.trans_lt hn)⟩
  have hf : Function.Injective f := by
    intro n k h
    have hv : n.val.factorization 2 = k.val.factorization 2 := congrArg Fin.val h
    exact Subtype.ext ((hord n).symm.trans (hv ▸ hord k))
  have hcard : O.card ≤ m := by
    simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective f hf
  have hm2 : 2 * m ≤ 2 ^ m := by
    have hle : m ≤ 2 ^ (m - 1) := by
      have h := Nat.lt_two_pow_self (n := m - 1)
      omega
    calc
      _ ≤ 2 * 2 ^ (m - 1) := Nat.mul_le_mul_left _ hle
      _ = 2 ^ m := by
        rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m)]
  let S := ∑ n ∈ O, gWith HasNonsolvableBinaryCoreQuotientWithEightSylowSeven n
  have hsum : 32 * 2 ^ m * S ≤ O.card * g (2 ^ m) := calc
    _ = ∑ n ∈ O, 32 * 2 ^ m * gWith HasNonsolvableBinaryCoreQuotientWithEightSylowSeven n :=
      mul_sum _ _ _
    _ ≤ ∑ _n ∈ O, g (2 ^ m) := by
      apply sum_le_sum
      intro n hn
      have hlt : n < 2 ^ m := (mem_Ico.mp (mem_filter.mp hn).1).2
      have heq := hord ⟨n, hn⟩
      change 2 ^ n.factorization 2 * 21 = n at heq
      exact heq ▸ mul_odd_twenty_one_eight_sylow_seven_core_count_le
        (L := 32) hpower hm hM hbudget (heq.symm ▸ hlt)
    _ = _ := by simp
  change 64 * S ≤ g (2 ^ m)
  apply Nat.le_of_mul_le_mul_left (c := 2 ^ m) _ (Nat.two_pow_pos m)
  calc
    _ = 2 * (32 * 2 ^ m * S) := by ring
    _ ≤ 2 * (O.card * g (2 ^ m)) := Nat.mul_le_mul_left _ hsum
    _ = (2 * O.card) * g (2 ^ m) := (mul_assoc _ _ _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ hcard).trans hm2)

end Erdos1160

/-- info: 'Erdos1160.mul_sum_odd_twenty_one_eight_sylow_seven_core_count_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_sum_odd_twenty_one_eight_sylow_seven_core_count_le
