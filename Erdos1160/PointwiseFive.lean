module

public import Erdos1160.OrderThirty
public import Erdos1160.OrderThirtyTwoLower
public import Erdos1160.OrderTwentyFour
public import Erdos1160.OrderTwentySeven
public import Erdos1160.OrderTwicePrimeSquare
public import Erdos1160.PointwiseFour

/-!
# Pointwise comparison through exponent five

The lower bound at order thirty-two dominates the mixed-order counts.
Prime, prime-square and small-cofactor counts cover the other orders.
-/

@[expose] public section

namespace Erdos1160

/-- The pointwise comparison holds for `m ≤ 5` without an assumed table of group counts. -/
theorem pointwise_le_five {n m : ℕ} (hn : 0 < n) (hnm : n ≤ 2 ^ m) (hm : m ≤ 5) :
    g n ≤ g (2 ^ m) := by
  by_cases hm' : m ≤ 4
  · exact pointwise_le_four hn hnm hm'
  have hfive : m = 5 := by omega
  subst m
  change n ≤ 32 at hnm
  change g n ≤ g 32
  by_cases hn' : n ≤ 16
  · exact (pointwise_le_four (m := 4) hn hn' (by decide)).trans
      (g_pow_mono (r := 4) (s := 5) (by decide))
  have h32 := thirty_four_le_g_thirty_two
  have htwo : 2 ≤ g 32 := by omega
  have hthree : 3 ≤ g 32 := by omega
  have height : 8 ≤ g 32 := by omega
  have hone : 1 ≤ g 32 := one_le_g (by decide)
  have h20 : g 20 ≤ 8 := by
    simpa only [g_four] using g_prime_mul_le_of_lt Nat.prime_five (by decide : 0 < 4) (by decide)
  have h21 : g 21 ≤ 3 := by
    simpa only [g_prime Nat.prime_three, mul_one] using
      g_prime_mul_le_of_lt Nat.prime_seven (by decide : 0 < 3) (by decide)
  have h28 : g 28 ≤ 8 := by
    simpa only [g_four] using g_prime_mul_le_of_lt Nat.prime_seven (by decide : 0 < 4) (by decide)
  interval_cases n
  · rw [g_prime (by decide : Nat.Prime 17)]
    exact hone
  · exact g_eighteen_le_five.trans (by omega)
  · rw [g_prime (by decide : Nat.Prime 19)]
    exact hone
  · exact h20.trans height
  · exact h21.trans hthree
  · exact (g_twice_prime_le_two (by decide : Nat.Prime 11) (by decide)).trans htwo
  · rw [g_prime (by decide : Nat.Prime 23)]
    exact hone
  · exact g_twenty_four_le_thirty_three.trans (by omega)
  · rw [show 25 = 5 ^ 2 by decide, g_prime_sq Nat.prime_five]
    exact htwo
  · exact (g_twice_prime_le_two (by decide : Nat.Prime 13) (by decide)).trans htwo
  · exact g_twenty_seven_le_five.trans (by omega)
  · exact h28.trans height
  · rw [g_prime (by decide : Nat.Prime 29)]
    exact hone
  · exact g_thirty_le.trans (by omega)
  · rw [g_prime (by decide : Nat.Prime 31)]
    exact hone
  · exact le_rfl

/-- info: 'Erdos1160.pointwise_le_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pointwise_le_five

end Erdos1160
