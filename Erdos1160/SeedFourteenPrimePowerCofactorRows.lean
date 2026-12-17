module

public import Erdos1160.CoprimeSylowAutomorphismProduct
public import Erdos1160.Order1024ClassBound
public import Erdos1160.Order6561Count
import Erdos1160.PrimeGroupCode
import Erdos1160.PrimeTransferSplitCount
import all Erdos1160.CumulativeElevenUpperHalfRegular

public section

open Finset

namespace Erdos1160.SeedFourteen

set_option maxRecDepth 8192

private theorem sylowLinearBound_prime_power {p q a : ℕ} (hp : p.Prime)
    (B : ℕ) (hb : ∀ d : Fin (a + 1),
      p ^ padicValNat p ((range d.val).prod fun i => q ^ d.val - q ^ i) ≤ B) :
    sylowLinearBound p q a ≤ B := by
  unfold sylowLinearBound
  apply Finset.sup_le
  intro d hd
  rw [Nat.factorization_def _ hp]
  exact hb ⟨d, mem_range.mp hd⟩

theorem order11264_count_le : g 11264 ≤ 1193273757268086620160 := by
  let seedFourteenElevenPrime : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hctrl : ∀ d : Fin (1024 + 1), d.val ∣ 1024 → d.val ≡ 1 [MOD 11] →
      d.val = 1 ∨ (11 * (1024 / d.val)).Coprime (11 - 1) := by decide +kernel
  have h := g_prime_mul_le_of_sylow_transfer_aut_bound (m := 1024) (B := 11)
    (p := 11) (by decide) (by decide) (by decide) hctrl (by decide) (by
      intro N hN S
      have hA := card_sylow_mulAut_le_prod_linear_of_not_dvd_card
        (p := 11) (G := N) (by rw [hN]; decide) S
      rw [hN, show (1024 : ℕ).primeFactors = {2} by decide +kernel, prod_singleton,
        show (1024 : ℕ).factorization 2 = 10 by decide +kernel] at hA
      exact hA.trans (sylowLinearBound_prime_power (by decide) 11 (by decide +kernel)))
  exact h.trans (Nat.mul_le_mul_left _ order1024_classes_le_two_pow60)

theorem order13122_count_le : g 13122 ≤ 973063661710219690834703333777220 := by
  let seedFourteenDoubleTernaryPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := g_prime_mul_le_of_sylow_transfer_aut_bound (m := 6561) (B := 2 ^ 19)
    (p := 2) (by decide) (by decide) (by decide) (fun d _ _ => Or.inr (by simp)) (by decide) (by
      intro N hN S
      have hA := card_sylow_mulAut_le_prod_linear_of_not_dvd_card
        (p := 2) (G := N) (by rw [hN]; decide) S
      rw [hN, show (6561 : ℕ).primeFactors = {3} by decide +kernel, prod_singleton,
        show (6561 : ℕ).factorization 3 = 8 by decide +kernel] at hA
      exact hA.trans (sylowLinearBound_prime_power (by decide) (2 ^ 19) (by decide +kernel)))
  exact h.trans (Nat.mul_le_mul_left _ Order6561.order6561_count_le)

theorem order13312_count_le : g 13312 ≤ 1180591620717411303424 := by
  have h := g_le_of_sylow_prime_certificate (n := 13312) (p := 13) (by decide +kernel)
  exact h.trans (Nat.mul_le_mul_left _ order1024_classes_le_two_pow60)

theorem order15625_count_le : g 15625 ≤ 5 ^ 35 := by
  let seedFourteenQuinaryPrime : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  exact PrimePresentation.g_prime_pow_le (p := 5) (n := 6)

end Erdos1160.SeedFourteen
