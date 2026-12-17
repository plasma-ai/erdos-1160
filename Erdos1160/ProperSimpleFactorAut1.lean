module

public import Erdos1160.ProperSimpleFactorBudget

@[expose] public section

open Finset

namespace Erdos1160.SeedThirteen

def properAutOrders1 : Finset ℕ := [660, 720, 756, 840, 960, 1008, 1040, 1080].toFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem properSimpleAutCap1_sound (H : FiniteGrp.{0}) (hi : IsSimpleGroup H)
    (hna : ¬ IsMulCommutative H) (hm : Nat.card H ∈ properAutOrders1) :
    Nat.card (MulAut H) ≤ properSimpleAutCap (Nat.card H) := by
  let : IsSimpleGroup H := hi
  have hns : ¬ Group.IsSolvable H := fun h => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr h⟩⟩
  simp only [properAutOrders1, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with he | he | he | he | he | he | he | he
  · have h := simpleAutMultiple_dvd_bound H (by rw [he]; decide)
    rw [he] at h ⊢
    exact Nat.le_of_dvd (by decide) h
  · rw [he]
    exact card_mulAut_le_of_prime_order_generator_test (p := 5) (q := 144) (r := 3) (M := 36)
      (by decide) (by decide) (by decide) (by decide)
      (by rw [← socleFactoredDivisors_eq]; decide +kernel)
      (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns
  · rw [he]
    exact card_mulAut_le_of_prime_order_generator_test (p := 7) (q := 108) (r := 3) (M := 36)
      (by decide) (by decide) (by decide) (by decide)
      (by rw [← socleFactoredDivisors_eq]; decide +kernel)
      (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns
  · rw [he]
    exact card_mulAut_le_of_prime_order_generator_test (p := 5) (q := 168) (r := 3) (M := 21)
      (by decide) (by decide) (by decide) (by decide)
      (by rw [← socleFactoredDivisors_eq]; decide +kernel)
      (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns
  · rw [he]
    exact card_mulAut_le_of_prime_order_generator_test (p := 5) (q := 192) (r := 3) (M := 96)
      (by decide) (by decide) (by decide) (by decide)
      (by rw [← socleFactoredDivisors_eq]; decide +kernel)
      (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns
  · rw [he]
    exact card_mulAut_le_of_prime_order_generator_test (p := 7) (q := 144) (r := 3) (M := 36)
      (by decide) (by decide) (by decide) (by decide)
      (by rw [← socleFactoredDivisors_eq]; decide +kernel)
      (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns
  · rw [he]
    exact card_mulAut_le_of_prime_order_generator_test (p := 13) (q := 80) (r := 2) (M := 40)
      (by decide) (by decide) (by decide) (by decide)
      (by rw [← socleFactoredDivisors_eq]; decide +kernel)
      (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns
  · rw [he]
    exact card_mulAut_le_of_prime_order_generator_test (p := 5) (q := 216) (r := 3) (M := 36)
      (by decide) (by decide) (by decide) (by decide)
      (by rw [← socleFactoredDivisors_eq]; decide +kernel)
      (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns

end Erdos1160.SeedThirteen
