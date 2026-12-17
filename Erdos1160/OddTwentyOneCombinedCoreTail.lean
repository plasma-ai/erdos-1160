module

public import Erdos1160.OddTwentyOneEightSylowSevenSum
public import Erdos1160.OddTwentyOneOrder1344Tail

import Mathlib.Tactic.Ring

/-!
# A common allowance for the counted odd-part-twenty-one quotients
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- The order-168, order-336, and selected order-1344 quotient classes
together fit the original factor-64 allowance. -/
theorem mul_sum_counted_odd_twenty_one_core_quotients_le
    {M C m : ℕ} (hpower : PowerUpperBound M C) (hm : 256 ≤ m) (hM : 10 * M ≤ 7 * m)
    (hbudget : 64 * C ≤ 2 ^ m) :
    64 * (∑ n ∈ Ico 1 (2 ^ m) with oddPart n = 21,
      (gWith HasNonsolvableBinaryCoreQuotientWithEightSylowSeven n +
        gWith (CountedOddTwentyOneOrder1344At m (n.factorization 2)) n)) ≤ g (2 ^ m) := by
  let O := (Ico 1 (2 ^ m)).filter fun n => oddPart n = 21
  have hord {n : ℕ} (hn : n ∈ O) : 2 ^ n.factorization 2 * 21 = n :=
    (mem_filter.mp hn).2 ▸ two_pow_mul_oddPart n
  have hcard : O.card ≤ m := calc
    _ ≤ (range m).card := by
      apply card_le_card_of_injOn (fun n => n.factorization 2)
      · intro n hn
        have hlt : n < 2 ^ m := (mem_Ico.mp (mem_filter.mp hn).1).2
        have hle : 2 ^ n.factorization 2 ≤ n := calc
          _ ≤ 2 ^ n.factorization 2 * 21 := Nat.le_mul_of_pos_right _ (by decide)
          _ = _ := hord hn
        exact mem_range.mpr ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hle.trans_lt hlt))
      · intro n hn k hk h
        exact (hord hn).symm.trans ((congrArg (fun u : ℕ => 2 ^ u * 21) h).trans (hord hk))
    _ = _ := card_range _
  have hroom : 4 * m ≤ 2 ^ m := calc
    _ ≤ 8 * (m - 3 + 1) := by omega
    _ ≤ 8 * 2 ^ (m - 3) := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt Nat.lt_two_pow_self)
    _ = _ := by
      rw [show (8 : ℕ) = 2 ^ 3 from rfl, mul_comm, ← pow_add, Nat.sub_add_cancel (by omega : 3 ≤ m)]
  have hbudget' : 32 * C ≤ 2 ^ m :=
    (Nat.mul_le_mul_right C (by decide : 32 ≤ 64)).trans hbudget
  apply Nat.le_of_mul_le_mul_left (c := 2 ^ m) _ (Nat.two_pow_pos m)
  calc
    _ = 4 * (∑ n ∈ O, 16 * 2 ^ m *
          (gWith HasNonsolvableBinaryCoreQuotientWithEightSylowSeven n +
            gWith (CountedOddTwentyOneOrder1344At m (n.factorization 2)) n)) := by
      rw [← mul_sum]
      ring
    _ ≤ 4 * (∑ _n ∈ O, g (2 ^ m)) := by
      apply Nat.mul_le_mul_left
      apply sum_le_sum
      intro n hn
      let a := n.factorization 2
      have heq : 2 ^ a * 21 = n := hord hn
      have hlt : 2 ^ a * 21 < 2 ^ m := heq.symm ▸ (mem_Ico.mp (mem_filter.mp hn).1).2
      have hA : 32 * 2 ^ m * gWith HasNonsolvableBinaryCoreQuotientWithEightSylowSeven n ≤
          g (2 ^ m) := heq ▸ mul_odd_twenty_one_eight_sylow_seven_core_count_le
            (L := 32) hpower hm hM hbudget hlt
      have hB : 32 * 2 ^ m * gWith (CountedOddTwentyOneOrder1344At m a) n ≤
          g (2 ^ m) := heq ▸ mul_counted_odd_twenty_one_order1344_at_le
            (L := 32) hpower hm hM hbudget' hlt
      have htwo (v : ℕ) : 32 * 2 ^ m * v = 2 * (16 * 2 ^ m * v) := by ring
      rw [htwo] at hA hB
      change 16 * 2 ^ m * (gWith HasNonsolvableBinaryCoreQuotientWithEightSylowSeven n +
        gWith (CountedOddTwentyOneOrder1344At m a) n) ≤ g (2 ^ m)
      rw [Nat.mul_add]
      omega
    _ = (4 * O.card) * g (2 ^ m) := by simp [mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ hcard).trans hroom)

/-- The faithful action on Sylow two cosets bounds the binary exponent
of every binary-core-free quotient of odd part twenty-one. -/
theorem binary_exponent_le_eighteen_of_odd_twenty_one_core_free
    {Q : Type*} [Group Q] [Finite Q] {u : ℕ} (hQ : Nat.card Q = 2 ^ u * 21)
    (hcore : ∀ N : Subgroup Q, N.Normal → IsPGroup 2 N → N = ⊥) : u ≤ 18 := by
  obtain ⟨f, hf⟩ := exists_injective_perm_twenty_one_of_trivial_binary_core hQ hcore
  have hd := Subgroup.card_dvd_of_injective f hf
  rw [Nat.card_perm, Nat.card_fin, hQ] at hd
  have hd2 : 2 ^ u ∣ (21 : ℕ).factorial := (Nat.dvd_mul_right _ _).trans hd
  by_contra! hu
  have h19 : (2 : ℕ) ^ 19 ∣ 2 ^ u := Nat.pow_dvd_pow _ (by omega)
  exact (by decide : ¬ (2 : ℕ) ^ 19 ∣ (21 : ℕ).factorial) (h19.trans hd2)

end Erdos1160

/-- info: 'Erdos1160.mul_sum_counted_odd_twenty_one_core_quotients_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_sum_counted_odd_twenty_one_core_quotients_le

/-- info: 'Erdos1160.binary_exponent_le_eighteen_of_odd_twenty_one_core_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.binary_exponent_le_eighteen_of_odd_twenty_one_core_free
