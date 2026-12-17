module

public import Erdos1160.ProperSimpleFactorBudget

@[expose] public section

open Finset

namespace Erdos1160.SeedThirteen

def properAutOrders0 : Finset ℕ := [60, 120, 168, 336, 360, 420, 480, 504].toFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem properSimpleAutCap0_sound (H : FiniteGrp.{0}) (hi : IsSimpleGroup H)
    (hna : ¬ IsMulCommutative H) (hm : Nat.card H ∈ properAutOrders0) :
    Nat.card (MulAut H) ≤ properSimpleAutCap (Nat.card H) := by
  let : IsSimpleGroup H := hi
  have hns : ¬ Group.IsSolvable H := fun h => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr h⟩⟩
  simp only [properAutOrders0, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with he | he | he | he | he | he | he | he
  · have h := simpleAutMultiple_dvd_bound H (by rw [he]; decide)
    rw [he] at h ⊢
    exact Nat.le_of_dvd (by decide) h
  · rw [he]
    exact card_mulAut_le_of_prime_order_generator_test (p := 5) (q := 24) (r := 2) (M := 6)
      (by decide) (by decide) (by decide) (by decide)
      (by rw [← socleFactoredDivisors_eq]; decide +kernel)
      (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns
  · have h := simpleAutMultiple_dvd_bound H (by rw [he]; decide)
    rw [he] at h ⊢
    exact Nat.le_of_dvd (by decide) h
  · have h := simpleAutMultiple_dvd_bound H (by rw [he]; decide)
    rw [he] at h ⊢
    exact Nat.le_of_dvd (by decide) h
  · have h := simpleAutMultiple_dvd_bound H (by rw [he]; decide)
    rw [he] at h ⊢
    exact Nat.le_of_dvd (by decide) h
  · rw [he]
    exact card_mulAut_le_of_prime_order_generator_test (p := 7) (q := 60) (r := 2) (M := 15)
      (by decide) (by decide) (by decide) (by decide)
      (by rw [← socleFactoredDivisors_eq]; decide +kernel)
      (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns
  · rw [he]
    exact card_mulAut_le_of_prime_order_generator_test (p := 5) (q := 96) (r := 3) (M := 16)
      (by decide) (by decide) (by decide) (by decide)
      (by rw [← socleFactoredDivisors_eq]; decide +kernel)
      (by rw [← socleFactoredDivisors_eq]; decide +kernel) H he hns
  · have h := simpleAutMultiple_dvd_bound H (by rw [he]; decide)
    rw [he] at h ⊢
    exact Nat.le_of_dvd (by decide) h

end Erdos1160.SeedThirteen
