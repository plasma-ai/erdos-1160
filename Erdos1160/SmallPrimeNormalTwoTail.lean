module

public import Erdos1160.SmallPrimeNormalTwo

/-!
# The normal Sylow two tail for four small odd primes
-/

@[expose] public section

open Finset

namespace Erdos1160

private theorem sum_four_pow_le (k : ℕ) : ∑ a ∈ range (k + 1), (4 : ℕ) ^ a ≤ 2 * 4 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [sum_range_succ, pow_succ]
    omega

private theorem mul_sum_four_pow_g_le {M C m L : ℕ} (hpower : PowerUpperBound M C)
    (hm : 9 ≤ m) (hM : M ≤ m - 2) (hbudget : L * C ^ 3 ≤ 2 ^ (m - 1)) :
    L * (∑ a ∈ range (m - 2), 4 ^ a * g (2 ^ a)) ≤ g (2 ^ m) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  rw [show k + 3 - 2 = k + 1 by omega] at hM ⊢
  rw [show k + 3 - 1 = k + 2 by omega] at hbudget
  have hweight : (∑ a ∈ range (k + 1), 4 ^ a * g (2 ^ a)) ≤ (2 * 4 ^ k) * g (2 ^ k) := by
    calc
      _ ≤ ∑ a ∈ range (k + 1), 4 ^ a * g (2 ^ k) := by
        apply sum_le_sum
        intro a ha
        exact Nat.mul_le_mul_left _ (g_pow_mono (Nat.le_of_lt_succ (mem_range.mp ha)))
      _ = (∑ a ∈ range (k + 1), 4 ^ a) * g (2 ^ k) := by rw [sum_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ (sum_four_pow_le k)
  have hfirst := two_pow_mul_g_le hpower (k := k) (by omega) (by omega)
  have hsecond := two_pow_mul_g_le hpower (k := k + 1) (by omega) (by omega)
  have hthird := two_pow_mul_g_le hpower (k := k + 2) (by omega) (by omega)
  let W : ℕ := 2 * 4 ^ k
  let Q : ℕ := 2 ^ (k + 2) * W
  have hW : W = 2 ^ (k + 1) * 2 ^ k := by
    dsimp [W]
    rw [pow_succ, ← show (2 : ℕ) * 2 = 4 by decide, mul_pow]
    ring
  have hcompare : Q * g (2 ^ k) ≤ C ^ 3 * g (2 ^ (k + 3)) := by
    calc
      _ = 2 ^ (k + 2) * (2 ^ (k + 1) * (2 ^ k * g (2 ^ k))) := by
        change 2 ^ (k + 2) * W * g (2 ^ k) = _
        rw [hW]
        ring
      _ ≤ 2 ^ (k + 2) * (2 ^ (k + 1) * (C * g (2 ^ (k + 1)))) := by gcongr
      _ = 2 ^ (k + 2) * (C * (2 ^ (k + 1) * g (2 ^ (k + 1)))) := by ring
      _ ≤ 2 ^ (k + 2) * (C * (C * g (2 ^ (k + 2)))) := by gcongr
      _ = C * (C * (2 ^ (k + 2) * g (2 ^ (k + 2)))) := by ring
      _ ≤ C * (C * (C * g (2 ^ (k + 3)))) := by gcongr
      _ = _ := by ring
  refine Nat.le_of_mul_le_mul_right (c := Q) ?_ (by unfold Q W; positivity)
  calc
    _ ≤ L * (W * g (2 ^ k)) * Q := by gcongr
    _ = (L * W) * (Q * g (2 ^ k)) := by ring
    _ ≤ (L * W) * (C ^ 3 * g (2 ^ (k + 3))) := by gcongr
    _ = (L * C ^ 3) * W * g (2 ^ (k + 3)) := by ring
    _ ≤ 2 ^ (k + 2) * W * g (2 ^ (k + 3)) := by gcongr
    _ = _ := by change Q * _ = _ * Q; exact mul_comm _ _

private theorem mul_sum_normal_two_oddPart_small_prime_le {p M C m L : ℕ}
    (hp : p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13) (hpower : PowerUpperBound M C)
    (hm : 9 ≤ m) (hM : M ≤ m - 2) (hbudget : L * C ^ 3 ≤ 2 ^ (m - 1)) :
    L * (∑ n ∈ Ico 1 (2 ^ m) with oddPart n = p, gWith HasNormalSylowTwo n) ≤ g (2 ^ m) := by
  have hdata : p.Prime ∧ 2 ≤ Nat.log 2 p := by rcases hp with rfl | rfl | rfl | rfl <;> decide
  have hsum := sum_lt_pow_oddPart_eq_prime_le hdata.1 m (gWith HasNormalSylowTwo)
  have hpoint : (∑ a ∈ range (m - Nat.log 2 p), gWith HasNormalSylowTwo (p * 2 ^ a)) ≤
      ∑ a ∈ range (m - Nat.log 2 p), 4 ^ a * g (2 ^ a) :=
    sum_le_sum fun _ _ => normal_sylow_two_small_prime_classes_le hp
  have hsubset : range (m - Nat.log 2 p) ⊆ range (m - 2) :=
    range_mono (Nat.sub_le_sub_left hdata.2 m)
  have hfinished := hsum.trans (hpoint.trans (sum_le_sum_of_subset hsubset))
  exact (Nat.mul_le_mul_left L hfinished).trans (mul_sum_four_pow_g_le hpower hm hM hbudget)

/-- The four groups of normal Sylow two contributions fit half of the
nonnormal odd Sylow budget for the four small primes. -/
theorem thirtyTwo_mul_sum_normal_two_small_prime_le {M C m : ℕ} (hpower : PowerUpperBound M C)
    (hm : 9 ≤ m) (hM : M ≤ m - 2) (hbudget : 128 * C ^ 3 ≤ 2 ^ (m - 1)) :
    32 * (∑ n ∈ Ico 1 (2 ^ m) with oddPart n ∈ ({5, 7, 11, 13} : Finset ℕ),
      gWith HasNormalSylowTwo n) ≤ g (2 ^ m) := by
  have h5 := mul_sum_normal_two_oddPart_small_prime_le (p := 5) (Or.inl rfl) hpower hm hM hbudget
  have h7 := mul_sum_normal_two_oddPart_small_prime_le (p := 7) (Or.inr (Or.inl rfl)) hpower hm hM hbudget
  have h11 := mul_sum_normal_two_oddPart_small_prime_le (p := 11)
    (Or.inr (Or.inr (Or.inl rfl))) hpower hm hM hbudget
  have h13 := mul_sum_normal_two_oddPart_small_prime_le (p := 13)
    (Or.inr (Or.inr (Or.inr rfl))) hpower hm hM hbudget
  have hsplit :
      (∑ n ∈ Ico 1 (2 ^ m) with oddPart n ∈ ({5, 7, 11, 13} : Finset ℕ), gWith HasNormalSylowTwo n) =
      (∑ n ∈ Ico 1 (2 ^ m) with oddPart n = 5, gWith HasNormalSylowTwo n) +
      (∑ n ∈ Ico 1 (2 ^ m) with oddPart n = 7, gWith HasNormalSylowTwo n) +
      (∑ n ∈ Ico 1 (2 ^ m) with oddPart n = 11, gWith HasNormalSylowTwo n) +
      (∑ n ∈ Ico 1 (2 ^ m) with oddPart n = 13, gWith HasNormalSylowTwo n) := by
    simp only [sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro n _
    by_cases h5 : oddPart n = 5
    · simp [h5]
    by_cases h7 : oddPart n = 7
    · simp [h7]
    by_cases h11 : oddPart n = 11
    · simp [h11]
    by_cases h13 : oddPart n = 13
    · simp [h13]
    simp [h5, h7, h11, h13]
  rw [hsplit]
  omega

end Erdos1160

/-- info: 'Erdos1160.thirtyTwo_mul_sum_normal_two_small_prime_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.thirtyTwo_mul_sum_normal_two_small_prime_le
