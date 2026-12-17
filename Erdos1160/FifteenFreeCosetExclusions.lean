module

public import Erdos1160.FreeCosetPrimeNormalizer
public import Erdos1160.SylowIndexCondition
import all Erdos1160.PrimeSylowNormalizerIncidence

/-!
# Incompatible normalizer orders at a forced index

An index forced by Sylow intersections can have a prime divisor `p`
occurring only once in the group order. The Sylow `p`-subgroup then acts
freely on the cosets. Its normalizer must fit inside the normalizer of a
product of disjoint `p`-cycles in the permutation group.
-/

@[expose] public section

open Finset Subgroup Equiv Erdos1160.SeedThirteen

namespace Erdos1160.SeedFifteen

private abbrev FreeActionObstruction (n i : ℕ) : Prop :=
  ∃ p ∈ i.primeFactors, n = p * (n / p) ∧ ¬ p ∣ n / p ∧
    ∀ r ∈ socleFactoredDivisors (n / p), primeSylowIncidenceConditions 1 n p r →
      let k := i / p
      ¬ (if k = 1 then n / r ∣ p * (p - 1)
        else n / r * 2 ∣ p ^ k * k.factorial * (p - 1))

private theorem no_free_action_obstruction {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    {n : ℕ} (hG : Nat.card G = n) (hn : 2 < n) (hns : ¬ Group.IsSolvable G)
    (K : Subgroup G) (ht : K ≠ ⊤) : ¬ FreeActionObstruction n K.index := by
  rintro ⟨p, hp, he, hnp, h⟩
  have hprime := Nat.prime_of_mem_primeFactors hp
  let : Fact p.Prime := ⟨hprime⟩
  let P : Sylow p G := default
  obtain ⟨hP, hN, hr, hc⟩ := actual_incidence_conditions 1 hn hG he hnp hns P
  let k := K.index / p
  have hd : K.index = k * p := (Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hp)).symm
  have hk : 0 < k := Nat.pos_of_ne_zero fun h =>
    K.index_ne_zero_of_finite (hd.trans (by rw [h, zero_mul]))
  apply h _ (socleFactoredDivisors_eq _ ▸ hr) hc
  rw [← hN]
  split
  · next h₁ =>
      have hi : K.index ≤ p + 1 := by rw [hd, show k = 1 from h₁, one_mul]; omega
      obtain ⟨f, hf⟩ := exists_embedding_perm_of_le hi
        (exists_embedding_of_simple_subgroup_index K ht rfl)
      have hc : Nat.card (P.toSubgroup.map f) = p := (card_map_of_injective hf).trans hP
      rw [← card_map_of_injective (K := normalizer (P : Set G)) hf]
      exact (card_dvd_of_le (le_normalizer_map f (H := P.toSubgroup))).trans
        (card_normalizer_prime_perm_succ_dvd hprime (Fintype.card_fin _) _ hc)
  · next h₁ =>
      have hk₁ : k ≠ 1 := h₁
      apply two_mul_normalizer_dvd_of_free_cosets P hP (by omega)
        (hG ▸ hn) K ht hd
      have hc := K.card_mul_index.trans (hG.trans he)
      rw [hd, ← mul_assoc, mul_comm p (n / p)] at hc
      have hh := Nat.eq_of_mul_eq_mul_right hprime.pos hc
      exact fun hdvd => hnp (hh ▸ dvd_mul_of_dvd_left hdvd k)

private abbrev IndexObstruction (n s : ℕ) : Prop :=
  let m := ordCompl[s] n
  2 ≤ n.factorization s ∧ 1 < m ∧
    ∀ i ∈ socleFactoredDivisors m, 1 < i → (i ≤ 32 → n ∣ i.factorial) →
      SylowIndexCondition s m i → FreeActionObstruction n i

private theorem simple_zero_of_index_obstruction {n s : ℕ} (hs : s.Prime)
    (hn : 2 < n) (he : 2 ∣ n) (h : IndexObstruction n s) :
    gWith (fun G => IsSimpleGroup G) n = 0 := by
  change (classesWith (fun G => IsSimpleGroup G) n).ncard = 0
  rw [Set.ncard_eq_zero (classesWith_finite _ n)]
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro _ ⟨G, ⟨hG, hi⟩, rfl⟩
  let : IsSimpleGroup G := hi
  have hns : ¬ Group.IsSolvable G := by
    intro hsol
    let : IsMulCommutative G := ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hsol⟩⟩
    have hp : n.Prime := hG ▸ IsSimpleGroup.prime_card
    rcases (Nat.dvd_prime hp).mp he with h | h <;> omega
  obtain ⟨H, ht, hd, hi⟩ := exists_subgroup_of_sylow_index hs h.1 h.2.1
    (Nat.not_dvd_ordCompl hs (by omega : n ≠ 0))
    (hG.trans (Nat.ordProj_mul_ordCompl_eq_self n s).symm)
  have hc := (IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore).resolve_right
    (fun he => ht (top_le_iff.mp (he ▸ H.normalCore_le)))
  have hf := card_core_quotient_dvd_factorial H
  rw [← index_eq_card, hc, index_bot, hG] at hf
  exact no_free_action_obstruction hG hn hns H ht (h.2.2 _
    (socleFactoredDivisors_eq _ ▸ Nat.mem_divisors.mpr ⟨hd, h.2.1.ne_zero⟩)
    (one_lt_index_of_ne_top ht) (fun _ => hf) hi)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem simple_20400_eq_zero : gWith (fun G => IsSimpleGroup G) 20400 = 0 :=
  simple_zero_of_index_obstruction (s := 5) (by decide) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem simple_21888_eq_zero : gWith (fun G => IsSimpleGroup G) 21888 = 0 :=
  simple_zero_of_index_obstruction (s := 2) (by decide) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem simple_25344_eq_zero : gWith (fun G => IsSimpleGroup G) 25344 = 0 :=
  simple_zero_of_index_obstruction (s := 2) (by decide) (by decide) (by decide)
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem simple_32340_eq_zero : gWith (fun G => IsSimpleGroup G) 32340 = 0 :=
  simple_zero_of_index_obstruction (s := 7) (by decide) (by decide) (by decide)
    (by decide +kernel)

end Erdos1160.SeedFifteen
