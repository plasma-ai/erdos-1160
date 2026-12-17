module

public import Erdos1160.UniformBoundedOddPart
import Mathlib.Data.Nat.Find

/-! # Every fixed bounded odd-part range has vanishing relative mass -/

@[expose] public section

open Filter Finset

namespace Erdos1160

/-- Every bounded range with odd part at least thirty-three has vanishing relative mass on the full dyadic interval. -/
theorem eventually_mul_sum_bounded_odd_part_le {M C : ℕ} (hpower : PowerUpperBound M C) (Q L : ℕ) :
    ∀ᶠ m : ℕ in atTop, L * (∑ n ∈ Ico 1 (2 ^ m) with 33 ≤ oddPart n ∧ oddPart n ≤ Q, g n) ≤ g (2 ^ m) := by
  classical
  filter_upwards [eventually_mul_sum_bounded_odd_part_diagonal_le hpower Q (2 * L),
    eventually_mul_sum_relative_odd_height_le hpower Q (2 * L)] with m hlow hhigh
  let I := Ico 1 (2 ^ m)
  let S := I.filter (fun n => 33 ≤ oddPart n ∧ oddPart n ≤ Q)
  let H (n : ℕ) := relativeOddHeight (oddPart n) ≤ m - (n.factorization 2 + 1)
  have h₁ : S.filter H ⊆ I.filter (fun n => oddPart n ≤ Q ∧ H n) := by
    intro n hn
    obtain ⟨hs, hh⟩ := mem_filter.mp hn
    obtain ⟨hi, _, hQ⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨hi, hQ, hh⟩
  have h₂ : S.filter (fun n => ¬ H n) ⊆ I.filter (BoundedOddHallDiagonal Q m) := by
    intro n hn
    obtain ⟨hs, hh⟩ := mem_filter.mp hn
    obtain ⟨hi, h33, hQ⟩ := mem_filter.mp hs
    obtain ⟨hn₁, hnm⟩ := mem_Ico.mp hi
    let q := oddPart n
    let t := m - (n.factorization 2 + 1)
    have hq := odd_oddPart (by omega : n ≠ 0)
    have hs : n.factorization 2 + q.log2 < m := by
      apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      rw [pow_add]
      exact ((Nat.mul_le_mul_left _ (Nat.log2_self_le hq.pos.ne')).trans_eq (two_pow_mul_oddPart n)).trans_lt hnm
    have hω := six_mul_card_primeFactors_le_log2_add_twenty_seven hq
    change ¬ max 5 (9 * q.primeFactors.card / 2 + 1) ≤ t at hh
    change 6 * q.primeFactors.card ≤ q.log2 + 27 at hω
    have ht : q.log2 ≤ t := by dsimp [t]; omega
    exact mem_filter.mpr ⟨hi, h33, hQ, show t ≤ 81 by omega⟩
  have hu := (Nat.mul_le_mul_left (2 * L) (sum_le_sum_of_subset h₁ (f := g))).trans hhigh
  have hv := (Nat.mul_le_mul_left (2 * L) (sum_le_sum_of_subset h₂ (f := g))).trans hlow
  change L * (∑ n ∈ S, g n) ≤ g (2 ^ m)
  rw [← sum_filter_add_sum_filter_not S H g, Nat.mul_add]
  rw [Nat.mul_assoc] at hu hv
  exact (show ∀ x y z : ℕ, 2 * x ≤ z → 2 * y ≤ z → x + y ≤ z by omega) _ _ _ hu hv

/-- Some cutoff tends to infinity while all groups below it still have vanishing relative mass. -/
theorem exists_unbounded_odd_part_cutoff {M C : ℕ} (hpower : PowerUpperBound M C) :
    ∃ b : ℕ → ℕ, Tendsto b atTop atTop ∧ ∀ m,
      b m * (∑ n ∈ Ico 1 (2 ^ m) with 33 ≤ oddPart n ∧ oddPart n ≤ b m, g n) ≤ g (2 ^ m) := by
  classical
  let P (m k : ℕ) := k * (∑ n ∈ Ico 1 (2 ^ m) with 33 ≤ oddPart n ∧ oddPart n ≤ k, g n) ≤ g (2 ^ m)
  let b (m : ℕ) := Nat.findGreatest (P m) m
  refine ⟨b, tendsto_atTop.mpr ?_, fun m => Nat.findGreatest_spec (Nat.zero_le m) (show P m 0 by simp [P])⟩
  intro k
  filter_upwards [eventually_ge_atTop k, eventually_mul_sum_bounded_odd_part_le hpower k k] with m hm h
  exact Nat.le_findGreatest hm h

/-- A diverging odd-part cutoff eventually forces any fixed distance from the top binary exponent. -/
theorem eventually_relative_gap_of_moving_odd_part {b : ℕ → ℕ} (hb : Tendsto b atTop atTop) (s : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ n < 2 ^ m, b m < oddPart n → s ≤ m - (n.factorization 2 + 1) := by
  filter_upwards [tendsto_atTop.mp hb (2 ^ s)] with m hm n hnm hn
  have hpow : (2 : ℕ) ^ (n.factorization 2 + s) < 2 ^ m := by
    rw [pow_add]
    exact ((Nat.mul_le_mul_left _ (hm.trans hn.le)).trans_eq (two_pow_mul_oddPart n)).trans_lt hnm
  have hgap := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hpow
  omega

end Erdos1160

/-- info: 'Erdos1160.eventually_relative_gap_of_moving_odd_part' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.eventually_relative_gap_of_moving_odd_part
