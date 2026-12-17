module

public import Erdos1160.OrderSixteenLower
public import Erdos1160.OrderTwelve
public import Erdos1160.PrimeSquareAndFifteen
public import Erdos1160.PrimeTimesSmaller

/-!
# The pointwise comparison through exponent four

Small group counts give the pointwise comparison up to order sixteen.
The upper bounds below order sixteen are paired with seven explicit
isomorphism classes at order sixteen.
-/

@[expose] public section

namespace Erdos1160

/-- The pointwise comparison holds for `m ≤ 4` without a table of group counts. -/
theorem pointwise_le_four {n m : ℕ} (hn : 0 < n) (hnm : n ≤ 2 ^ m) (hm : m ≤ 4) :
    g n ≤ g (2 ^ m) := by
  by_cases hm' : m ≤ 3
  · exact pointwise_le_three hn hnm hm'
  have hfour : m = 4 := by omega
  subst m
  change n ≤ 16 at hnm
  change g n ≤ g 16
  by_cases hn' : n ≤ 8
  · exact (pointwise_le_three (m := 3) hn hn' (by decide)).trans
      (g_pow_mono (r := 3) (s := 4) (by decide))
  have hseven := seven_le_g_sixteen
  have htwo : 2 ≤ g 16 := by omega
  have hone : 1 ≤ g 16 := one_le_g (by decide)
  interval_cases n
  · rw [g_nine]
    exact htwo
  · exact (g_twice_prime_le_two Nat.prime_five (by decide)).trans htwo
  · rw [g_prime (by decide : Nat.Prime 11)]
    exact hone
  · exact g_twelve_le_seven.trans hseven
  · rw [g_prime (by decide : Nat.Prime 13)]
    exact hone
  · exact (g_twice_prime_le_two Nat.prime_seven (by decide)).trans htwo
  · rw [g_fifteen]
    exact hone
  · exact le_rfl

end Erdos1160
