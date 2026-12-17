module

public import Erdos1160.FifteenPrimePairModels
public import Erdos1160.IndexPrimeTwoGeneratorCount
public import Erdos1160.LinkedSylowNormalizerIncidence
public import Erdos1160.SylowMarkedTwoGenerators
import all Erdos1160.PrimeSylowNormalizerIncidence
import Mathlib.Data.Finset.NatDivisors

/-! # Four simple-group bounds from pairs of prime orders -/

@[expose] public section

open Equiv Subgroup
open scoped Pointwise

namespace Erdos1160.SeedFifteen

private theorem pair_divisors_eq_factor_product (n : ℕ) (hn : n ≠ 0) :
    n.divisors = (n.primeFactorsList.map Nat.divisors).prod := by
  rw [← List.nat_divisors_prod, Nat.prod_primeFactorsList hn]

private theorem action_of_binary_sylow_index {n d : ℕ} (hd : 1 < d) (he : n = 2 ^ 9 * d)
    (ho : ¬ 2 ∣ d) (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = n) :
    ∃ f : G →* Perm (Fin d), Function.Injective f := by
  let P : Sylow 2 G := default
  have hi := (sylow_card_index_of_card_eq_prime_pow_mul P (hG.trans he) ho).2
  have hne : P.toSubgroup ≠ ⊤ := by
    intro ht
    rw [ht, index_top] at hi
    omega
  exact exists_embedding_of_simple_subgroup_index P.toSubgroup hne hi

private theorem action_order25500 (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 25500) :
    ∃ f : G →* Perm (Fin 51), Function.Injective f := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let P : Sylow 5 G := default
  have hP := sylow_card_index_of_card_eq_prime_pow_mul P (a := 3) (k := 204) hG (by decide)
  have hd : Nat.card (Sylow 5 G) ∈ (204 : ℕ).divisors :=
    Nat.mem_divisors.mpr ⟨hP.2 ▸ P.card_dvd_index, by decide⟩
  have htest : ∀ r ∈ (204 : ℕ).divisors, r ≡ 1 [MOD 5] → r ≤ 51 := by decide +kernel
  have hle := htest _ hd (card_sylow_modEq_one 5 G)
  let H := normalizer (P : Set G)
  have hne : H ≠ ⊤ := by
    intro h
    let : P.toSubgroup.Normal := normalizer_eq_top_iff.mp h
    have hc := hP.1
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal P.toSubgroup with hb | ht
    · rw [hb, card_bot] at hc
      contradiction
    · rw [ht, card_top, hG] at hc
      contradiction
  exact exists_embedding_perm_of_le hle (exists_embedding_of_simple_subgroup_index H hne
    P.card_eq_index_normalizer.symm)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem action_order18720 (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 18720) :
    ∃ f : G →* Perm (Fin 40), Function.Injective f := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hns : ¬ Group.IsSolvable G := by
    intro hs
    let : IsMulCommutative G := ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hs⟩⟩
    have hprime : Nat.Prime 18720 := hG ▸ IsSimpleGroup.prime_card
    have he := (Nat.dvd_prime hprime).mp (by decide : 2 ∣ 18720)
    omega
  let P : Sylow 13 G := default
  let Q : Sylow 5 G := default
  have hP (S : Sylow 13 G) := actual_incidence_conditions (n := 18720) (a := 1440) 0
    (by decide) hG (by decide) (by decide) hns S
  have hQ (S : Sylow 5 G) := actual_incidence_conditions (n := 18720) (a := 3744) 0
    (by decide) hG (by decide) (by decide) hns S
  have hpq := linkedSylowIncidence_of_actual (fun S => (hP S).1) (fun S => (hP S).2.1) Q (hQ Q).1 (hQ Q).2.1
  have hqp := linkedSylowIncidence_of_actual (fun S => (hQ S).1) (fun S => (hQ S).2.1) P (hP P).1 (hP P).2.1
  have htest : ∀ r ∈ (1440 : ℕ).divisors, 1 < r → r ≡ 1 [MOD 13] →
      ∀ s ∈ (3744 : ℕ).divisors, 1 < s → s ≡ 1 [MOD 5] →
        linkedSylowIncidence 18720 13 5 r s → linkedSylowIncidence 18720 5 13 s r → r = 40 := by
    rw [pair_divisors_eq_factor_product 1440 (by decide), pair_divisors_eq_factor_product 3744 (by decide)]
    decide +kernel
  have hc := htest _ (hP P).2.2.1 (hP P).2.2.2.1 (hP P).2.2.2.2.1
    _ (hQ Q).2.2.1 (hQ Q).2.2.2.1 (hQ Q).2.2.2.2.1 hpq hqp
  let H := normalizer (P : Set G)
  have hi : H.index = 40 := P.card_eq_index_normalizer.symm.trans hc
  have hne : H ≠ ⊤ := by intro h; rw [h, index_top] at hi; contradiction
  exact exists_embedding_of_simple_subgroup_index H hne hi

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem gWith_order18720_simple_le : gWith (fun G => IsSimpleGroup G) 18720 ≤ 719086691026942239374324067320880 := by
  have htest : primePairDivisorTest 18720 13 3 := by
    unfold primePairDivisorTest
    rw [pair_divisors_eq_factor_product 18720 (by decide)]
    decide +kernel
  exact (simple_le_prime_pair_models (p := 13) (q := 3) (a := 1440) (d := 40)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) htest
    (fun G hi hG => @action_order18720 G hi hG)).trans (by decide +kernel)

theorem gWith_order25500_simple_le : gWith (fun G => IsSimpleGroup G) 25500 ≤ 637630756665533181115745600839139325 := by
  have htest : primePairDivisorTest 25500 17 2 := by
    unfold primePairDivisorTest
    rw [pair_divisors_eq_factor_product 25500 (by decide)]
    decide +kernel
  exact (simple_le_prime_pair_models (p := 17) (q := 2) (a := 1500) (d := 51)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) htest
    (fun G hi hG => @action_order25500 G hi hG)).trans (by decide +kernel)

theorem gWith_order26112_simple_le : gWith (fun G => IsSimpleGroup G) 26112 ≤ 637630756665533181115745600839139325 := by
  have htest : primePairDivisorTest 26112 17 2 := by
    unfold primePairDivisorTest
    rw [pair_divisors_eq_factor_product 26112 (by decide)]
    decide +kernel
  exact (simple_le_prime_pair_models (p := 17) (q := 2) (a := 1536) (d := 51)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) htest
    (fun G hi hG => @action_of_binary_sylow_index 26112 51 (by decide) (by decide) (by decide) G hi hG)).trans (by decide +kernel)

theorem gWith_order28160_simple_le : gWith (fun G => IsSimpleGroup G) 28160 ≤ 3922154668609965591041496026523690106875 := by
  have htest : primePairDivisorTest 28160 11 2 := by
    unfold primePairDivisorTest
    rw [pair_divisors_eq_factor_product 28160 (by decide)]
    decide +kernel
  exact (simple_le_prime_pair_models (p := 11) (q := 2) (a := 2560) (d := 55)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) htest
    (fun G hi hG => @action_of_binary_sylow_index 28160 55 (by decide) (by decide) (by decide) G hi hG)).trans (by decide +kernel)

end Erdos1160.SeedFifteen
