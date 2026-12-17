module

public import Erdos1160.LargerOddPartsPointwise
public import Erdos1160.OddPartThreePointwiseTail
public import Erdos1160.PowerMonotone
public import Erdos1160.SmallOddPartsPointwise

import Mathlib.Data.Nat.Log

/-!
# Pointwise comparison for odd parts below thirty-three
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- Multiplying the order by a power of two weakly increases the group count. -/
theorem g_two_pow_mul_mono_left (q : ℕ) {a b : ℕ} (hab : a ≤ b) :
    g (2 ^ a * q) ≤ g (2 ^ b * q) := by
  refine monotone_nat_of_le_succ (f := fun k => g (2 ^ k * q)) (fun k => ?_) hab
  rw [pow_succ', mul_assoc]
  exact g_le_g_two_mul _

/-- Every positive order at most `2^m` with odd part below thirty-three has
at most as many isomorphism classes as `2^m`, once `m ≥ 35740`. -/
theorem g_le_g_two_pow_of_oddPart_lt_thirty_three {n m : ℕ}
    (hn : 0 < n) (hnm : n ≤ 2 ^ m) (hm : 35740 ≤ m) (hodd : oddPart n < 33) :
    g n ≤ g (2 ^ m) := by
  let q := oddPart n
  let a := n.factorization 2
  have hq := odd_oddPart hn.ne'
  have he : 2 ^ a * q = n := two_pow_mul_oddPart n
  have ha : a ≤ m := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp <|
    (Nat.le_mul_of_pos_right (2 ^ a) hq.pos).trans (he.trans_le hnm)
  have hclass : ∀ i : Fin 33, Odd i.val →
      i.val = 1 ∨ i.val ∈ ({5, 7, 11, 13} : Finset ℕ) ∨
      i.val ∈ ({9, 15} : Finset ℕ) ∨ i.val = 3 ∨
      (17 ≤ i.val ∧ i.val.Prime) ∨ i.val = 21 ∨ i.val = 25 ∨ i.val = 27 := by
    decide +kernel
  have hqclass := hclass ⟨q, hodd⟩ hq
  simp only at hqclass
  rcases hqclass with h1 | hprime | hnineFifteen | htail
  · rw [eq_two_pow_of_oddPart_eq_one h1]
    exact g_pow_mono ha
  · have h := eight_mul_g_le_g_two_pow_of_small_prime_oddPart hn hnm (by omega) hprime
    omega
  · have h := two_mul_g_le_g_two_pow_of_oddPart_nine_or_fifteen hn hnm (by omega) hnineFifteen
    omega
  -- Raise the binary exponent until the first dyadic endpoint is `2 ^ m`.
  let b := m - Nat.clog 2 q
  have hclog : Nat.clog 2 q ≤ m - a := by
    apply Nat.clog_le_of_le_pow
    apply Nat.le_of_mul_le_mul_left (c := 2 ^ a) _ (Nat.two_pow_pos a)
    rw [he, ← pow_add, Nat.add_sub_of_le ha]
    exact hnm
  have hclog5 : Nat.clog 2 q ≤ 5 :=
    Nat.clog_le_of_le_pow (show q ≤ 2 ^ 5 by change q ≤ 32; omega)
  have hbm : b + Nat.clog 2 q = m := by dsimp [b]; omega
  have hb : 0 < b := by dsimp [b]; omega
  rw [← he]
  refine (g_two_pow_mul_mono_left q (a := a) (b := b) (by dsimp [b]; omega)).trans ?_
  rcases htail with h3 | ⟨hq17, hp⟩ | h21 | h25 | h27
  · rw [h3] at hbm ⊢
    change b + 2 = m at hbm
    rw [← hbm, mul_comm]
    exact g_three_mul_two_pow_le_of_25018_le (by omega)
  · rw [← hbm]
    exact g_two_pow_mul_large_prime_le_at_first_dyadic hb hp hq17 (by rw [hbm]; omega)
  · rw [h21] at hbm ⊢
    change b + 5 = m at hbm
    rw [← hbm]
    exact g_two_pow_mul_twenty_one_le_at_first_dyadic (by omega)
  · rw [h25] at hbm ⊢
    change b + 5 = m at hbm
    rw [← hbm]
    exact g_two_pow_mul_twenty_five_le_at_first_dyadic (by omega)
  · rw [h27] at hbm ⊢
    change b + 5 = m at hbm
    rw [← hbm]
    exact g_two_pow_mul_twenty_seven_le_at_first_dyadic (by omega)

end Erdos1160

/-- info: 'Erdos1160.g_two_pow_mul_mono_left' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_two_pow_mul_mono_left

/-- info: 'Erdos1160.g_le_g_two_pow_of_oddPart_lt_thirty_three' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_le_g_two_pow_of_oddPart_lt_thirty_three
