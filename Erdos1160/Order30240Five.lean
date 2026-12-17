module

public import Erdos1160.Order23520Characters
import all Erdos1160.Order1980SylowEleven
import all Erdos1160.Order23520Characters
import all Erdos1160.PrimeSylowNormalizerIncidence

/-!
# Commuting Sylow subgroups of orders five and seven at order 30240

A Sylow seven-normalizer of order 105 centralizes the subgroup of order
five in its centralizer. Its index in the five-centralizer must be one
modulo seven. The possible five-normalizer orders rule this out.
-/

@[expose] public section

open Subgroup Finset Erdos1160.CharacterRows Erdos1160.SeedThirteen Erdos1160.SeedFifteen

namespace Erdos1160.Order30240

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

private theorem incompatible_index : ∀ r ∈ socleFactoredDivisors 6048,
    primeSylowIncidenceConditions 3 30240 5 r →
    ∀ t ∈ (4 : ℕ).divisors, 1 < t → t ∣ 30240 / r →
    105 ∣ 30240 / r / t → ¬ 30240 / r / t / 105 ≡ 1 [MOD 7] := by decide +kernel

theorem five_centralizer {G : Type} [Group G] [Fintype G] [IsSimpleGroup G]
    (hG : Nat.card G = 30240) (hns : ¬ Group.IsSolvable G)
    (P : Sylow 7 G) (hP : Nat.card P = 7)
    (hC : Nat.card (centralizer (P : Set G)) = 7 * 5)
    (hN : Nat.card (normalizer (P : Set G)) = 105) : False := by
  classical
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨K, _, hK, _, hNK⟩ :=
    prime_centralizer_complement P.toSubgroup hP P.not_dvd_index
  have hk : Nat.card K = 5 := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 7) (hK.symm.trans hC)
  obtain ⟨Q, hle⟩ := (IsPGroup.of_card (show Nat.card K = 5 ^ 1 from hk)).exists_le_sylow
  obtain ⟨hQ, hM, hr, hcond⟩ := actual_incidence_conditions 3 (a := 6048)
    (by decide) hG rfl (by decide) hns Q
  have he := eq_of_le_of_card_ge hle (hk.symm ▸ hQ.le : Nat.card Q ≤ Nat.card K)
  have hsub : normalizer (P : Set G) ≤ normalizer (K : Set G) := by
    intro g hg
    apply mem_normalizer_iff.mpr
    intro x
    refine ⟨hNK g hg x, fun hx => ?_⟩
    simpa [mul_assoc] using hNK g⁻¹ ((normalizer (P : Set G)).inv_mem hg) _ hx
  subst K
  have hc := le_centralizer_of_coprime_prime_normalizer Q.toSubgroup
    (normalizer (P : Set G)) hQ hsub (by rw [hN]; decide)
  obtain ⟨hd, hi⟩ := relative_index P _ hc
  obtain ⟨ht, hdiv, hgt⟩ := order1680_prime_sylow_centralizer_arithmetic hns Q hQ
  let t := Nat.card (Q : Subgroup G).normalizerMonoidHom.range
  have hsize : 30240 / Nat.card (Sylow 5 G) = Nat.card (centralizer (Q : Set G)) * t :=
    hM.symm.trans ht.symm
  have hval : 30240 / Nat.card (Sylow 5 G) / t = Nat.card (centralizer (Q : Set G)) := by
    rw [hsize, Nat.mul_div_cancel _ (lt_trans Nat.zero_lt_one hgt)]
  rw [hN] at hd hi
  rw [← socleFactoredDivisors_eq] at hr
  exact incompatible_index _ hr hcond t (Nat.mem_divisors.mpr ⟨hdiv, by decide⟩) hgt
    (hsize ▸ dvd_mul_left _ _) (hval ▸ hd) (hval ▸ hi)

end Erdos1160.Order30240
