module

public import Erdos1160.PointwiseFive
public import Erdos1160.PrimeCofactor

/-!
# The remaining comparisons through exponent six

Primes, prime squares and groups with a normal prime-order subgroup cover
all but five of the new orders.
-/

@[expose] public section

namespace Erdos1160

private theorem g_forty_two_le_twelve : g 42 ≤ 12 := by
  simpa only [g_six] using g_prime_mul_le_of_lt Nat.prime_seven (by decide : 0 < 6) (by decide)

private theorem g_forty_five_le_eighteen : g 45 ≤ 18 := by
  have h : g (5 * 9) ≤ 9 * g 9 := by
    apply g_prime_mul_le_of_unique_sylow_count Nat.prime_five (by decide : Nat.Coprime 5 9)
    intro d hd hm
    have hle := Nat.le_of_dvd (by decide : 0 < 9) hd
    interval_cases d
    all_goals norm_num [Nat.ModEq] at *
  simpa only [g_nine] using h

private theorem g_sixty_three_le_eighteen : g 63 ≤ 18 := by
  have h : g (7 * 9) ≤ 9 * g 9 := by
    apply g_prime_mul_le_of_unique_sylow_count Nat.prime_seven (by decide : Nat.Coprime 7 9)
    intro d hd hm
    have hle := Nat.le_of_dvd (by decide : 0 < 9) hd
    interval_cases d
    all_goals norm_num [Nat.ModEq] at *
  simpa only [g_nine] using h

private theorem prime_le_sixty_four (h64 : 50 ≤ g 64) {p : ℕ} (hp : p.Prime) :
    g p ≤ g 64 := by rw [g_prime hp]; omega

private theorem twice_prime_le_sixty_four (h64 : 50 ≤ g 64) {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    g (2 * p) ≤ g 64 := (g_twice_prime_le_two hp hp2).trans (by omega)

private theorem small_cofactor_le_sixty_four (h64 : 50 ≤ g 64) {p k : ℕ} (hp : p.Prime)
    (hk : 0 < k) (hkp : k < p) (h : k * g k ≤ 50) : g (p * k) ≤ g 64 :=
  (g_prime_mul_le_of_lt hp hk hkp).trans (h.trans h64)

private theorem compare_thirty_three_to_forty_eight (h64 : 50 ≤ g 64) (h36 : g 36 ≤ 50)
    (h48 : g 48 ≤ g 64) {n : ℕ} (hlo : 32 < n) (hhi : n ≤ 48) : g n ≤ g 64 := by
  interval_cases n
  · simpa only [Nat.reduceMul] using small_cofactor_le_sixty_four h64 (by decide : Nat.Prime 11) (by decide : 0 < 3) (by decide) (by rw [g_prime Nat.prime_three]; decide)
  · simpa only [Nat.reduceMul] using twice_prime_le_sixty_four h64 (by decide : Nat.Prime 17) (by decide)
  · simpa only [Nat.reduceMul] using small_cofactor_le_sixty_four h64 Nat.prime_seven (by decide : 0 < 5) (by decide) (by rw [g_prime Nat.prime_five]; decide)
  · exact h36.trans h64
  · exact prime_le_sixty_four h64 (by decide : Nat.Prime 37)
  · simpa only [Nat.reduceMul] using twice_prime_le_sixty_four h64 (by decide : Nat.Prime 19) (by decide)
  · simpa only [Nat.reduceMul] using small_cofactor_le_sixty_four h64 (by decide : Nat.Prime 13) (by decide : 0 < 3) (by decide) (by rw [g_prime Nat.prime_three]; decide)
  · exact g_forty_le.trans ((Nat.mul_le_mul_left 8 g_eight_le_five).trans (by omega))
  · exact prime_le_sixty_four h64 (by decide : Nat.Prime 41)
  · exact g_forty_two_le_twelve.trans (by omega)
  · exact prime_le_sixty_four h64 (by decide : Nat.Prime 43)
  · simpa only [Nat.reduceMul] using small_cofactor_le_sixty_four h64 (by decide : Nat.Prime 11) (by decide : 0 < 4) (by decide) (by rw [g_four]; decide)
  · exact g_forty_five_le_eighteen.trans (by omega)
  · simpa only [Nat.reduceMul] using twice_prime_le_sixty_four h64 (by decide : Nat.Prime 23) (by decide)
  · exact prime_le_sixty_four h64 (by decide : Nat.Prime 47)
  · exact h48

private theorem compare_forty_nine_to_sixty_four (h64 : 50 ≤ g 64)
    (h54 : g 54 ≤ 50) (h56 : g 56 ≤ 50) (h60 : g 60 ≤ 50)
    {n : ℕ} (hlo : 48 < n) (hhi : n ≤ 64) : g n ≤ g 64 := by
  interval_cases n
  · rw [show 49 = 7 ^ 2 by decide, g_prime_sq Nat.prime_seven]; omega
  · exact g_fifty_le_five.trans (by omega)
  · simpa only [Nat.reduceMul] using small_cofactor_le_sixty_four h64 (by decide : Nat.Prime 17) (by decide : 0 < 3) (by decide) (by rw [g_prime Nat.prime_three]; decide)
  · simpa only [Nat.reduceMul] using small_cofactor_le_sixty_four h64 (by decide : Nat.Prime 13) (by decide : 0 < 4) (by decide) (by rw [g_four]; decide)
  · exact prime_le_sixty_four h64 (by decide : Nat.Prime 53)
  · exact h54.trans h64
  · simpa only [Nat.reduceMul] using small_cofactor_le_sixty_four h64 (by decide : Nat.Prime 11) (by decide : 0 < 5) (by decide) (by rw [g_prime Nat.prime_five]; decide)
  · exact h56.trans h64
  · simpa only [Nat.reduceMul] using small_cofactor_le_sixty_four h64 (by decide : Nat.Prime 19) (by decide : 0 < 3) (by decide) (by rw [g_prime Nat.prime_three]; decide)
  · simpa only [Nat.reduceMul] using twice_prime_le_sixty_four h64 (by decide : Nat.Prime 29) (by decide)
  · exact prime_le_sixty_four h64 (by decide : Nat.Prime 59)
  · exact h60.trans h64
  · exact prime_le_sixty_four h64 (by decide : Nat.Prime 61)
  · simpa only [Nat.reduceMul] using twice_prime_le_sixty_four h64 (by decide : Nat.Prime 31) (by decide)
  · exact g_sixty_three_le_eighteen.trans (by omega)
  · exact le_rfl

/-- Five mixed-order comparisons, together with a lower bound at order sixty-four,
suffice to extend the unconditional range to exponent six. -/
theorem pointwise_le_six_of_mixed_orders (h64 : 50 ≤ g 64) (h36 : g 36 ≤ 50)
    (h48 : g 48 ≤ g 64) (h54 : g 54 ≤ 50) (h56 : g 56 ≤ 50) (h60 : g 60 ≤ 50)
    {n m : ℕ} (hn : 0 < n) (hnm : n ≤ 2 ^ m) (hm : m ≤ 6) : g n ≤ g (2 ^ m) := by
  by_cases hm' : m ≤ 5
  · exact pointwise_le_five hn hnm hm'
  have hsix : m = 6 := by omega
  subst m
  change n ≤ 64 at hnm
  change g n ≤ g 64
  by_cases hn' : n ≤ 32
  · exact (pointwise_le_five (m := 5) hn hn' (by decide)).trans (g_pow_mono (r := 5) (s := 6) (by decide))
  by_cases h48' : n ≤ 48
  · exact compare_thirty_three_to_forty_eight h64 h36 h48 (by omega) h48'
  · exact compare_forty_nine_to_sixty_four h64 h54 h56 h60 (by omega) hnm

/-- info: 'Erdos1160.pointwise_le_six_of_mixed_orders' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pointwise_le_six_of_mixed_orders

end Erdos1160
