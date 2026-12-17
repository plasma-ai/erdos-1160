module

public import Erdos1160.ProperSimpleFactorBudget

@[expose] public section

open Finset

namespace Erdos1160.SeedThirteen

def properAutOrders5 : Finset ℕ := [2808, 2880, 3024, 3120, 3168, 3240, 3360, 3432].toFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem properSimpleAutCap5_sound (H : FiniteGrp.{0}) (hi : IsSimpleGroup H)
    (hna : ¬ IsMulCommutative H) (hm : Nat.card H ∈ properAutOrders5) :
    Nat.card (MulAut H) ≤ properSimpleAutCap (Nat.card H) := by
  let : IsSimpleGroup H := hi
  have hns : ¬ Group.IsSolvable H := fun h => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr h⟩⟩
  simp only [properAutOrders5, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with he | he | he | he | he | he | he | he
  · rw [he]
    exact card_mulAut_le_of_prime_order_generator_test (p := 13) (q := 216) (r := 2) (M := 27)
      (by decide) (by decide) (by decide) (by decide)
      (by rw [← socleFactoredDivisors_eq]; decide +kernel)
      (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns
  · rw [he]
    exact card_mulAut_le_of_prime_order_generator_test (p := 5) (q := 576) (r := 4) (M := 96)
      (by decide) (by decide) (by decide) (by decide)
      (by rw [← socleFactoredDivisors_eq]; decide +kernel)
      (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns
  · rw [he]
    exact card_mulAut_le_of_prime_order_generator_test (p := 7) (q := 432) (r := 3) (M := 36)
      (by decide) (by decide) (by decide) (by decide)
      (by rw [← socleFactoredDivisors_eq]; decide +kernel)
      (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns
  · rw [he]
    exact card_mulAut_le_of_prime_order_generator_test (p := 13) (q := 240) (r := 3) (M := 40)
      (by decide) (by decide) (by decide) (by decide)
      (by rw [← socleFactoredDivisors_eq]; decide +kernel)
      (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns
  · rw [he]
    exact card_mulAut_le_of_prime_order_generator_test (p := 11) (q := 288) (r := 3) (M := 144)
      (by decide) (by decide) (by decide) (by decide)
      (by rw [← socleFactoredDivisors_eq]; decide +kernel)
      (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns
  · rw [he]
    exact card_mulAut_le_of_prime_order_generator_test (p := 5) (q := 648) (r := 4) (M := 81)
      (by decide) (by decide) (by decide) (by decide)
      (by rw [← socleFactoredDivisors_eq]; decide +kernel)
      (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns
  · rw [he]
    exact card_mulAut_le_of_prime_order_generator_test (p := 7) (q := 480) (r := 4) (M := 120)
      (by decide) (by decide) (by decide) (by decide)
      (by rw [← socleFactoredDivisors_eq]; decide +kernel)
      (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns
  · rw [he]
    exact card_mulAut_le_of_prime_order_generator_test (p := 13) (q := 264) (r := 2) (M := 66)
      (by decide) (by decide) (by decide) (by decide)
      (by rw [← socleFactoredDivisors_eq]; decide +kernel)
      (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns

end Erdos1160.SeedThirteen
