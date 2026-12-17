module

public import Erdos1160.PrimeSuccessorEvenNormalizer

public section

namespace Erdos1160.SeedThirteen

theorem false_of_simple_order4896 (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 4896)
    (hn : ¬ Group.IsSolvable G) : False :=
  false_of_prime_successor_even_normalizer_test (p := 17) (q := 288) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) G hG hn

theorem false_of_simple_order5952 (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 5952)
    (hn : ¬ Group.IsSolvable G) : False :=
  false_of_prime_successor_even_normalizer_test (p := 31) (q := 192) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) G hG hn

theorem false_of_simple_order6840 (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 6840)
    (hn : ¬ Group.IsSolvable G) : False :=
  false_of_prime_successor_even_normalizer_test (p := 19) (q := 360) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide) G hG hn

end Erdos1160.SeedThirteen
