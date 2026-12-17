module

public import Erdos1160.FourTimesOddHigmanBudget
public import Erdos1160.FourTimesOddSmallEndpoint
import Erdos1160.OddFifteenPointwise
import Erdos1160.PointwiseEleven
import Erdos1160.TwiceOddPointwise

/-! # The pointwise comparison at orders four times an odd integer coprime to three -/

@[expose] public section

namespace Erdos1160

/-- Every order four times an odd number coprime to three satisfies the
pointwise conjecture at every dyadic cutoff containing it. -/
theorem g_four_mul_odd_le_g_two_pow_of_not_three_dvd {q m : ℕ}
    (hq : Odd q) (h₃ : ¬ 3 ∣ q) (hnm : 4 * q ≤ 2 ^ m) : g (4 * q) ≤ g (2 ^ m) := by
  by_cases hm : m ≤ 11
  · exact pointwise_le_eleven (Nat.mul_pos (by decide) hq.pos) hnm hm
  by_cases h₁₂ : m = 12
  · subst m
    exact g_four_mul_odd_le_g_two_pow_twelve_of_not_three_dvd hq h₃ hnm
  exact (g_four_mul_odd_le_of_not_three_dvd hq h₃).trans
    (add_sq_fourth_mul_g_odd_le_g_two_pow hq h₃ hnm (by omega))

/-- The pointwise conjecture holds at every order divisible by neither eight nor twelve. -/
theorem g_le_g_two_pow_of_not_eight_or_twelve_dvd {n m : ℕ}
    (h₈ : ¬ 8 ∣ n) (h₁₂ : ¬ 12 ∣ n) (hnm : n ≤ 2 ^ m) : g n ≤ g (2 ^ m) := by
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨r, rfl⟩ := even_iff_two_dvd.mp he
    rcases Nat.even_or_odd r with hr | ho
    · obtain ⟨q, rfl⟩ := even_iff_two_dvd.mp hr
      have hq : Odd q := by rw [Nat.odd_iff]; omega
      have h₃ : ¬ 3 ∣ q := by omega
      have heq : 2 * (2 * q) = 4 * q := by omega
      rw [heq] at hnm ⊢
      exact g_four_mul_odd_le_g_two_pow_of_not_three_dvd hq h₃ hnm
    · exact g_two_mul_odd_le_g_two_pow ho hnm
  · exact g_odd_le_g_two_pow ho hnm

end Erdos1160

/-- info: 'Erdos1160.g_four_mul_odd_le_g_two_pow_of_not_three_dvd' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_four_mul_odd_le_g_two_pow_of_not_three_dvd

/-- info: 'Erdos1160.g_le_g_two_pow_of_not_eight_or_twelve_dvd' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_le_g_two_pow_of_not_eight_or_twelve_dvd
