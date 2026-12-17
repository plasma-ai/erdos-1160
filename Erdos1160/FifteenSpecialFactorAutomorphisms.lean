module

public import Erdos1160.PrimeSuccessorGeneratorGrowth
public import Erdos1160.SeedThirteenPrimeSocleDivisors
import Erdos1160.PrimeOrderGeneratorCensus
import all Erdos1160.Order1260SimpleDivisors

/-! # Automorphism bounds at orders 7056, 8640 and 11520 -/

@[expose] public section

open Finset Erdos1160.SeedThirteen

namespace Erdos1160.SeedFifteen

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem card_mulAut_order7056_le (G : FiniteGrp.{0}) [IsSimpleGroup G] (hg : Nat.card G = 7056) :
    Nat.card (MulAut G) ≤ 8916100448256 := by
  classical
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have hP (P : Sylow 7 G) :=
    sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 144) hg (by decide)
  let P : Sylow 7 G := default
  have test : ∀ d ∈ socleFactoredDivisors 144, d ≡ 1 [MOD 7] → d ≤ 36 := by decide +kernel
  have hM := test _
    (socleFactoredDivisors_eq _ ▸ Nat.mem_divisors.mpr ⟨(hP P).2 ▸ P.card_dvd_index, by decide⟩)
    (card_sylow_modEq_one 7 G)
  have hx := (card_prime_order_elements_le_sylow_mul (fun P => (hP P).1)).trans
    (Nat.mul_le_mul_right _ hM)
  obtain ⟨T, hT, ho, he⟩ := exists_generators_of_prime_order_test (p := 7) (r := 4) Nat.prime_seven
    (hg ▸ (by decide : 7 ∣ 7056)) hg (by decide)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel)
  exact (card_mulAut_le_prime_order_generator_choices T hT ho he
    (exists_prime_orderOf_dvd_card' (G := G) 7 (hg ▸ (by decide : 7 ∣ 7056)))).trans
    (Nat.pow_le_pow_left hx _)

private theorem aut_of_five_test (G : FiniteGrp.{0}) [IsSimpleGroup G] {n q M : ℕ}
    (hG : Nat.card G = n) (hns : ¬ Group.IsSolvable G) (hprod : n = 5 * q) (hq : ¬ 5 ∣ q)
    (hfree : ¬ 25 ∣ n)
    (ht : ∀ d ∈ n.divisors, 5 ∣ d → d < n → (n / d ≤ 32 → n ∣ (n / d).factorial) → d < 1080)
    (hM : ∀ d ∈ q.divisors, d ≡ 1 [MOD 5] → ¬ (n / d).Coprime 4 → d ≤ M) :
    Nat.card (MulAut G) ≤ (M * 4) ^ 4 := by
  classical
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hP (P : Sylow 5 G) : Nat.card P = 5 ∧ P.index = q := by
    simpa only [pow_one] using sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := q)
      (by simpa using hG.trans hprod) hq
  let P : Sylow 5 G := default
  let r := Nat.card (Sylow 5 G)
  let N := Subgroup.normalizer (P : Set G)
  have hN : Nat.card N = n / r := by
    have hh : Nat.card N * r = n := by
      rw [show r = N.index from P.card_eq_index_normalizer, N.card_mul_index, hG]
    rw [← hh, Nat.mul_div_cancel _ Nat.card_pos]
  have hr : r ≤ M := hM r (Nat.mem_divisors.mpr ⟨(hP P).2 ▸ P.card_dvd_index,
    (hP P).2 ▸ P.toSubgroup.index_ne_zero_of_finite⟩) (card_sylow_modEq_one 5 G)
    (fun hh => false_of_coprime_prime_sylow_normalizer hns P (hP P).1 (hN.symm ▸ hh))
  exact aut_le_of_successor_generator_choices (p := 5) (k := 3) Nat.prime_five
    ⟨q, hprod⟩ hfree hG ht ((card_prime_order_elements_le_sylow_mul (fun Q => (hP Q).1)).trans
      (Nat.mul_le_mul_right _ hr))

theorem card_mulAut_order8640_le (G : FiniteGrp.{0}) [IsSimpleGroup G] (hg : Nat.card G = 8640)
    (hns : ¬ Group.IsSolvable G) : Nat.card (MulAut G) ≤ 557256278016 := by
  exact aut_of_five_test (q := 1728) (M := 216) G hg hns (by decide) (by decide) (by decide)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel)

theorem card_mulAut_order11520_le (G : FiniteGrp.{0}) [IsSimpleGroup G] (hg : Nat.card G = 11520)
    (hns : ¬ Group.IsSolvable G) : Nat.card (MulAut G) ≤ 28179280429056 := by
  exact aut_of_five_test (q := 2304) (M := 576) G hg hns (by decide) (by decide) (by decide)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel)
    (by rw [← socleFactoredDivisors_eq]; decide +kernel)

end Erdos1160.SeedFifteen
