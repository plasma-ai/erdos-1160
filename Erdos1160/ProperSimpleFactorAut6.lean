module

public import Erdos1160.ProperSimpleFactorBudget

@[expose] public section

open Finset

namespace Erdos1160.SeedThirteen

def properAutOrders6 : Finset ℕ := [3744, 3780, 3960, 4032, 4080].toFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem properSimpleAutCap6_sound (H : FiniteGrp.{0}) (hi : IsSimpleGroup H)
    (hna : ¬ IsMulCommutative H) (hm : Nat.card H ∈ properAutOrders6) :
    Nat.card (MulAut H) ≤ properSimpleAutCap (Nat.card H) := by
  let : IsSimpleGroup H := hi
  have hns : ¬ Group.IsSolvable H := fun h => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr h⟩⟩
  simp only [properAutOrders6, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with he | he | he | he | he
  · rw [he]
    exact card_mulAut_le_of_prime_order_generator_test (p := 13) (q := 288) (r := 3) (M := 144)
      (by decide) (by decide) (by decide) (by decide)
      (by rw [← socleFactoredDivisors_eq]; decide +kernel)
      (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns
  · rw [he]
    exact card_mulAut_le_of_prime_order_generator_test (p := 7) (q := 540) (r := 4) (M := 36)
      (by decide) (by decide) (by decide) (by decide)
      (by rw [← socleFactoredDivisors_eq]; decide +kernel)
      (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns
  · rw [he]
    exact card_mulAut_le_of_prime_order_generator_test (p := 11) (q := 360) (r := 3) (M := 45)
      (by decide) (by decide) (by decide) (by decide)
      (by rw [← socleFactoredDivisors_eq]; decide +kernel)
      (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns
  · rw [he]
    exact card_mulAut_simple_4032_le H he hns
  · rw [he]
    exact card_mulAut_le_of_prime_order_generator_test (p := 17) (q := 240) (r := 2) (M := 120)
      (by decide) (by decide) (by decide) (by decide)
      (by rw [← socleFactoredDivisors_eq]; decide +kernel)
      (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns

end Erdos1160.SeedThirteen
