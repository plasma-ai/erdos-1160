module

public import Erdos1160.PairedPrimeFusionObstruction
public import Erdos1160.SimpleSylowDivisorSolvability
import Erdos1160.CyclicSylowInverseFusion
import all Erdos1160.Order1260SimpleDivisors

@[expose] public section

open Subgroup

namespace Erdos1160

/-- If every permissible Sylow count forces a normalizer of order twice the prime,
the ordinary-character edge obstruction excludes nonsolvable simple groups. -/
theorem false_of_forced_inverse_sylow {n p k q : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hpk : p = 2 * k + 1) (hn : n = p * q) (hpq : ¬ p ∣ q)
    (ht : ∀ r ∈ q.divisors, 1 < r → r ≡ 1 [MOD p] →
      ¬ (n / r).Coprime (p - 1) → n / r = 2 * p)
    (c : DegreeEdgeObstruction n p k) (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = n) (hns : ¬ Group.IsSolvable G) : False := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let : Fintype G := Fintype.ofFinite G
  let P : Sylow p G := default
  let N := normalizer (P : Set G)
  let r := Nat.card (Sylow p G)
  have hR : 0 < r := Nat.card_pos
  obtain ⟨hP, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := q)
    (by simpa using hG.trans hn) hpq
  rw [pow_one] at hP
  have hdiv : r ∣ q := hi ▸ P.card_dvd_index
  have hnz : q ≠ 0 := hi ▸ P.toSubgroup.index_ne_zero_of_finite
  have hr : 1 < r := lt_of_le_of_ne (by omega) (Ne.symm
    (false_of_unique_prime_sylow hns P hP))
  have hcard : Nat.card N = n / r := by
    have hmul : Nat.card N * r = n := by
      rw [show r = N.index from P.card_eq_index_normalizer, card_mul_index, hG]
    rw [← hmul, Nat.mul_div_cancel _ hR]
  have hN : Nat.card N = 2 * p := hcard.trans (ht r (Nat.mem_divisors.mpr ⟨hdiv, hnz⟩)
    hr (card_sylow_modEq_one p G) (fun h => false_of_coprime_prime_sylow_normalizer hns P hP (hcard.symm ▸ h)))
  obtain ⟨x, hx, hcent, hfusion⟩ := exists_generator_with_inverse_sylow_fusion hns P hP hN
  exact PairedPrime.false_of_power_fusion c hp2 hpk hG x hx hcent hfusion

end Erdos1160
