module

public import Erdos1160.PrimeSylowNormalizerIncidence
public import Erdos1160.SeedThirteenPrimeSocleDivisors
import all Erdos1160.PrimeSylowNormalizerIncidence

@[expose] public section

open Subgroup Finset

namespace Erdos1160.SeedThirteen

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem order6048_sylow_three_join_seven_eq_top (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 6048)
    (P : Sylow 3 G) (x : G) (hx : orderOf x = 7) : P.toSubgroup ⊔ zpowers x = ⊤ := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have hns : ¬ Group.IsSolvable G := by
    intro hh
    let : IsMulCommutative G := isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr hh)
    have hp : (Nat.card G).Prime := IsSimpleGroup.prime_card
    rw [hG] at hp
    have he := (Nat.dvd_prime hp).mp (by decide : 2 ∣ 6048)
    omega
  have h7 (Q : Sylow 7 G) := actual_incidence_conditions 4 (by decide : 2 < 6048) hG
    (by decide : 6048 = 7 * 864) (by decide) hns Q
  have hN7 (Q : Sylow 7 G) : ¬ 27 ∣ Nat.card (normalizer (Q : Set G)) := by
    have ht : ∀ d ∈ socleFactoredDivisors 864, primeSylowIncidenceConditions 4 6048 7 d → ¬ 27 ∣ 6048 / d := by decide +kernel
    rw [socleFactoredDivisors_eq] at ht
    rw [(h7 Q).2.1]
    exact ht _ (h7 Q).2.2.1 (h7 Q).2.2.2
  have hP : Nat.card P = 27 := (sylow_card_index_of_card_eq_prime_pow_mul P (a := 3) (k := 224) hG (by decide)).1
  let R := zpowers x
  have hR : Nat.card R = 7 := (Nat.card_zpowers x).trans hx
  have hpg : IsPGroup 7 R := IsPGroup.of_card (n := 1) (by rwa [pow_one])
  let Q := hpg.toSylow (show ¬ 7 ∣ R.index by rw [index_eq_card_div, hR, hG]; decide)
  let K := P.toSubgroup ⊔ zpowers x
  by_contra hne
  have hpK : P.toSubgroup ≤ K := le_sup_left
  have hQK : Q.toSubgroup ≤ K := le_sup_right
  have h7K : 7 ∣ Nat.card K := hR ▸ card_dvd_of_le hQK
  have h27K : 27 ∣ Nat.card K := hP ▸ card_dvd_of_le hpK
  have hcore := (IsSimpleGroup.eq_bot_or_eq_top_of_normal K.normalCore).resolve_right
    (fun he => hne (top_le_iff.mp (he ▸ K.normalCore_le)))
  have hf := card_core_quotient_dvd_factorial K
  rw [← index_eq_card, hcore, index_bot, hG, K.index_eq_card_div, hG] at hf
  have hlt := (card_lt_of_lt (lt_top_iff_ne_top.mpr (show K ≠ ⊤ from hne))).trans_eq (card_top.trans hG)
  have htest : ∀ k ∈ socleFactoredDivisors 6048, k < 6048 → 27 ∣ k → 7 ∣ k →
      (6048 / k ≤ 32 → 6048 ∣ (6048 / k).factorial) → k = 189 ∨ k = 378 := by decide +kernel
  have hc := htest _ (socleFactoredDivisors_eq 6048 ▸ Nat.mem_divisors.mpr ⟨hG ▸ K.card_subgroup_dvd_card, by decide⟩)
    hlt h27K h7K (fun _ => hf)
  let V := Q.subtype hQK
  have hV : Nat.card V = 7 := (Nat.card_congr (subgroupOfEquivOfLe hQK).toEquiv).trans hR
  have hd := V.card_dvd_index
  rw [Subgroup.index_eq_card_div, hV] at hd
  have ht : ∀ k ∈ ({189,378} : Finset ℕ), ∀ d ∈ socleFactoredDivisors (k / 7), d ≡ 1 [MOD 7] → d = 1 := by decide +kernel
  have hm : Nat.card K ∈ ({189,378} : Finset ℕ) := by rcases hc with h | h <;> simp [h]
  have hpos : Nat.card K / 7 ≠ 0 := by rcases hc with h | h <;> rw [h] <;> decide
  have hone := ht _ hm _ (socleFactoredDivisors_eq _ ▸ Nat.mem_divisors.mpr ⟨hd, hpos⟩) (card_sylow_modEq_one 7 K)
  let : Subsingleton (Sylow 7 K) := Finite.card_le_one_iff_subsingleton.mp hone.le
  have hKN : K ≤ normalizer (Q : Set G) := (normal_subgroupOf_iff_le_normalizer hQK).mp V.normal_of_subsingleton
  exact hN7 Q (h27K.trans (card_dvd_of_le hKN))

end Erdos1160.SeedThirteen
