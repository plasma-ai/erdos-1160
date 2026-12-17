module

public import Erdos1160.PrimeOrderGeneratorCensus
public import Erdos1160.SeedThirteenPrimeSocleDivisors

public section

namespace Erdos1160.SeedThirteen

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem card_mulAut_simple_1080_le (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 1080)
    (hn : ¬ Group.IsSolvable G) : Nat.card (MulAut G) ≤ 429981696 := by
  apply card_mulAut_le_of_prime_order_generator_test (p := 5) (q := 216) (r := 4) (M := 36)
    (by decide) (by decide) (by decide) (by decide) _ _ G hG hn
  · rw [← socleFactoredDivisors_eq]
    decide +kernel
  · rw [← socleFactoredDivisors_eq]
    decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem card_mulAut_simple_2520_le (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 2520)
    (hn : ¬ Group.IsSolvable G) : Nat.card (MulAut G) ≤ 373248000 := by
  apply card_mulAut_le_of_prime_order_generator_test (p := 7) (q := 360) (r := 3) (M := 120)
    (by decide) (by decide) (by decide) (by decide) _ _ G hG hn
  · rw [← socleFactoredDivisors_eq]
    decide +kernel
  · rw [← socleFactoredDivisors_eq]
    decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem card_mulAut_simple_3024_le (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 3024)
    (hn : ¬ Group.IsSolvable G) : Nat.card (MulAut G) ≤ 10077696 := by
  apply card_mulAut_le_of_prime_order_generator_test (p := 7) (q := 432) (r := 3) (M := 36)
    (by decide) (by decide) (by decide) (by decide) _ _ G hG hn
  · rw [← socleFactoredDivisors_eq]
    decide +kernel
  · rw [← socleFactoredDivisors_eq]
    decide +kernel

end Erdos1160.SeedThirteen
