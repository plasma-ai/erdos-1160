module

public import Erdos1160.Order5616SharedNine
public import Erdos1160.PrimeSylowNormalizerIncidence
import all Erdos1160.PrimeSylowNormalizerIncidence

/-! # The Sylow-thirteen normalizer and the degree-26 permutation actions -/

@[expose] public section

open Equiv Subgroup

namespace Erdos1160.Order5616

local instance order5616ActionPrimeThirteen : Fact (Nat.Prime 13) := ⟨by decide⟩

def HasCycleAction (d k : ℕ) (G : FiniteGrp.{0}) : Prop :=
  IsSimpleGroup G ∧ ¬ Group.IsSolvable G ∧ ∃ (f : G →* Perm (Fin d)) (z : G),
    Function.Injective f ∧ orderOf z = 13 ∧ (f z).cycleType = Multiset.replicate k 13

theorem thirteen_structure {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hG : Nat.card G = 5616) (hns : ¬ Group.IsSolvable G) (P : Sylow 13 G) :
    Nat.card P = 13 ∧ Nat.card (normalizer (P : Set G)) = 39 ∧ IsCoatom (normalizer (P : Set G)) := by
  obtain ⟨hp, hn, hd, ht⟩ := actual_incidence_conditions (a := 432) 5 (by decide : 2 < 5616) hG (by decide) (by decide) hns P
  have test : ∀ r ∈ (432 : ℕ).divisors, primeSylowIncidenceConditions 5 5616 13 r → r = 144 := by decide +kernel
  have hr := test _ hd ht
  let N := normalizer (P : Set G)
  have hN : Nat.card N = 39 := by simpa only [hr] using hn
  refine ⟨hp, hN, ?_⟩
  change IsCoatom N
  refine ⟨fun h => (by rw [h, card_top, hG] at hN; contradiction), ?_⟩
  intro M hlt
  by_contra hproper
  have hNM : N ≤ M := hlt.le
  have hPM := P.le_normalizer.trans hNM
  let R := P.subtype hPM
  have hRN : normalizer (R : Set M) = N.subgroupOf M := (subgroupOf_normalizer_eq hPM).symm
  have hNc : Nat.card (normalizer (R : Set M)) = 39 := by
    rw [hRN, Nat.card_congr (subgroupOfEquivOfLe hNM).toEquiv, hN]
  have hprod := (normalizer (R : Set M)).card_mul_index
  rw [hNc, ← R.card_eq_index_normalizer] at hprod
  have hMprod := M.card_mul_index
  rw [hG, ← hprod, Nat.mul_assoc] at hMprod
  have hdi : Nat.card (Sylow 13 M) * M.index = 144 := by omega
  have hgt := card_lt_of_lt hlt
  rw [hN, ← hprod] at hgt
  have hi := one_lt_index_of_ne_top hproper
  have hc : ∀ r ∈ (144 : ℕ).divisors, r ≡ 1 [MOD 13] → r = 1 ∨ r = 144 := by decide +kernel
  rcases hc _ (Nat.mem_divisors.mpr ⟨⟨_, hdi.symm⟩, by decide⟩) (card_sylow_modEq_one 13 M) with h | h
  · omega
  · rw [h] at hdi; omega

theorem actions_of_twenty_six (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 5616)
    (hns : ¬ Group.IsSolvable G) (f : G →* Perm (Fin 26)) (hf : Function.Injective f) :
    HasCycleAction 26 1 G ∨ HasCycleAction 26 2 G := by
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := G) 13 (by rw [hG]; decide)
  have ho := (orderOf_injective f hf z).trans hz
  have ht := Perm.cycleType_of_pow_prime_eq_one (ho ▸ pow_orderOf_eq_one (f z))
  have hs := (f z).sum_cycleType_le
  rw [Fintype.card_fin, ht, Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id] at hs
  have hn : (f z).cycleType.card ≠ 0 := fun h => by
    rw [Perm.card_cycleType_eq_zero.mp h, orderOf_one] at ho; contradiction
  have h : (f z).cycleType.card = 1 ∨ (f z).cycleType.card = 2 := by omega
  rcases h with h | h
  · exact Or.inl ⟨inferInstance, hns, f, z, hf, hz, h ▸ ht⟩
  · exact Or.inr ⟨inferInstance, hns, f, z, hf, hz, h ▸ ht⟩

end Erdos1160.Order5616
