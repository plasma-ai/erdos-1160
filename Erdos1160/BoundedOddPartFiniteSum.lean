module

public import Erdos1160.OddParts
public import Erdos1160.PowerMonotone

import Mathlib.Tactic.Ring

/-!
# Summing eventual bounds for bounded odd parts

Orders below the valuation cutoff lie in a fixed finite range. Their total
count fits any fixed share of the dyadic count at sufficiently large exponents.
-/

@[expose] public section

open Filter Finset

namespace Erdos1160

private theorem le_g_two_pow_succ (k : ℕ) : k ≤ g (2 ^ (k + 1)) := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
      exact Nat.succ_le_of_lt (ih.trans_lt
        (g_pow_strictMono (r := k + 1) (s := k + 1 + 1) (by omega) (by omega)))

open Classical in
/-- Per-order bounds above a fixed valuation cutoff give an eventual bound on
the entire sum when the admitted odd parts are bounded. -/
theorem eventually_mul_sum_bounded_odd_parts_le
    (P : ℕ → Prop) (Q A L : ℕ)
    (hhigh : ∀ᶠ m : ℕ in atTop, ∀ n, 0 < n → n < 2 ^ m → oddPart n ≤ Q →
      P (oddPart n) → A ≤ n.factorization 2 →
      (2 * L) * 2 ^ m * g n ≤ g (2 ^ m)) :
    ∀ᶠ m : ℕ in atTop, L * (∑ n ∈ Ico 1 (2 ^ m) with oddPart n ≤ Q ∧ P (oddPart n),
      g n) ≤ g (2 ^ m) := by
  let U := range (2 ^ A * Q + 1)
  let B := ∑ n ∈ U, g n
  obtain ⟨M, hM⟩ := eventually_atTop.1 hhigh
  refine eventually_atTop.2 ⟨max M ((2 * L) * B + 1), ?_⟩
  intro m hm
  let S := (Ico 1 (2 ^ m)).filter fun n => oddPart n ≤ Q ∧ P (oddPart n)
  let H := S.filter fun n => A ≤ n.factorization 2
  let T := S.filter fun n => ¬ A ≤ n.factorization 2
  have hcard : H.card ≤ 2 ^ m := (card_filter_le _ _).trans
    ((card_filter_le _ _).trans (by rw [Nat.card_Ico]; exact Nat.sub_le _ _))
  have htail : (2 * L) * (∑ n ∈ H, g n) ≤ g (2 ^ m) := by
    apply Nat.le_of_mul_le_mul_left (c := 2 ^ m) _ (Nat.two_pow_pos m)
    calc
      _ = ∑ n ∈ H, (2 * L) * 2 ^ m * g n := by rw [← mul_sum]; ring
      _ ≤ ∑ _ ∈ H, g (2 ^ m) := by
        apply sum_le_sum
        intro n hn
        obtain ⟨hnS, hna⟩ := mem_filter.mp hn
        obtain ⟨hnI, hnQ, hnP⟩ := mem_filter.mp hnS
        obtain ⟨hn1, hnm⟩ := mem_Ico.mp hnI
        exact hM m ((le_max_left _ _).trans hm) n (by omega) hnm hnQ hnP hna
      _ = H.card * g (2 ^ m) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hcard
  have hsub : T ⊆ U := by
    intro n hn
    obtain ⟨hnS, hna⟩ := mem_filter.mp hn
    obtain ⟨_, hnQ, _⟩ := mem_filter.mp hnS
    apply mem_range.mpr
    apply Nat.lt_succ_of_le
    calc
      n = 2 ^ n.factorization 2 * oddPart n := (two_pow_mul_oddPart n).symm
      _ ≤ 2 ^ A * Q :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega)) hnQ
  have hprefix : (2 * L) * (∑ n ∈ T, g n) ≤ g (2 ^ m) := by
    have hsum : (∑ n ∈ T, g n) ≤ B := sum_le_sum_of_subset hsub
    exact (Nat.mul_le_mul_left _ hsum).trans
      ((le_g_two_pow_succ ((2 * L) * B)).trans
        (g_pow_mono ((le_max_right _ _).trans hm)))
  have hsplit : (∑ n ∈ H, g n) + (∑ n ∈ T, g n) = ∑ n ∈ S, g n :=
    sum_filter_add_sum_filter_not S (fun n => A ≤ n.factorization 2) g
  change L * (∑ n ∈ S, g n) ≤ g (2 ^ m)
  rw [← hsplit, Nat.mul_add]
  rw [Nat.mul_assoc] at htail hprefix
  omega

end Erdos1160

/-- info: 'Erdos1160.eventually_mul_sum_bounded_odd_parts_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.eventually_mul_sum_bounded_odd_parts_le
