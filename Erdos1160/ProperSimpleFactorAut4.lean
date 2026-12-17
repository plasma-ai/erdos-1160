module

public import Erdos1160.ProperSimpleFactorBudget

@[expose] public section

open Finset

namespace Erdos1160.SeedThirteen

def properAutOrders4 : Finset ℕ := [2080, 2100, 2160, 2200, 2268, 2464, 2520, 2688].toFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem properSimpleAutCap4_sound (H : FiniteGrp.{0}) (hi : IsSimpleGroup H)
    (hna : ¬ IsMulCommutative H) (hm : Nat.card H ∈ properAutOrders4) :
    Nat.card (MulAut H) ≤ properSimpleAutCap (Nat.card H) := by
  let : IsSimpleGroup H := hi
  have hns : ¬ Group.IsSolvable H := fun h => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr h⟩⟩
  simp only [properAutOrders4, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with he | he | he | he | he | he | he | he
  · rw [he]
    exact card_mulAut_le_of_prime_order_generator_test (p := 13) (q := 160) (r := 2) (M := 40)
      (by decide) (by decide) (by decide) (by decide)
      (by rw [← socleFactoredDivisors_eq]; decide +kernel)
      (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns
  · rw [he]
    exact card_mulAut_le_of_prime_order_generator_test (p := 7) (q := 300) (r := 3) (M := 50)
      (by decide) (by decide) (by decide) (by decide)
      (by rw [← socleFactoredDivisors_eq]; decide +kernel)
      (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns
  · rw [he]
    exact card_mulAut_le_of_prime_order_generator_test (p := 5) (q := 432) (r := 4) (M := 216)
      (by decide) (by decide) (by decide) (by decide)
      (by rw [← socleFactoredDivisors_eq]; decide +kernel)
      (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns
  · rw [he]
    exact card_mulAut_le_of_prime_order_generator_test (p := 11) (q := 200) (r := 2) (M := 100)
      (by decide) (by decide) (by decide) (by decide)
      (by rw [← socleFactoredDivisors_eq]; decide +kernel)
      (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns
  · rw [he]
    exact card_mulAut_le_of_prime_order_generator_test (p := 7) (q := 324) (r := 3) (M := 162)
      (by decide) (by decide) (by decide) (by decide)
      (by rw [← socleFactoredDivisors_eq]; decide +kernel)
      (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns
  · rw [he]
    exact card_mulAut_le_of_prime_order_generator_test (p := 11) (q := 224) (r := 3) (M := 56)
      (by decide) (by decide) (by decide) (by decide)
      (by rw [← socleFactoredDivisors_eq]; decide +kernel)
      (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns
  · rw [he]
    exact card_mulAut_le_of_prime_order_generator_test (p := 7) (q := 360) (r := 3) (M := 120)
      (by decide) (by decide) (by decide) (by decide)
      (by rw [← socleFactoredDivisors_eq]; decide +kernel)
      (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns
  · rw [he]
    exact card_mulAut_le_of_prime_order_generator_test (p := 7) (q := 384) (r := 3) (M := 64)
      (by decide) (by decide) (by decide) (by decide)
      (by rw [← socleFactoredDivisors_eq]; decide +kernel)
      (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns

end Erdos1160.SeedThirteen
