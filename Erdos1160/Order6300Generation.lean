module

public import Erdos1160.PrimeSylowNormalizerIncidence
public import Erdos1160.SeedThirteenPrimeSocleDivisors
public import Erdos1160.PrimeSquareAutOrder
import all Erdos1160.PrimeSylowNormalizerIncidence

@[expose] public section

open Subgroup Finset

namespace Erdos1160.SeedThirteen

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem order6300_sylow_five_join_seven_eq_top (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 6300)
    (P : Sylow 5 G) (x : G) (hx : orderOf x = 7) : P.toSubgroup ⊔ zpowers x = ⊤ := by
  classical
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have hns : ¬ Group.IsSolvable G := by
    intro hh
    let : IsMulCommutative G := isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr hh)
    have hp : (Nat.card G).Prime := IsSimpleGroup.prime_card
    rw [hG] at hp
    have he := (Nat.dvd_prime hp).mp (by decide : 2 ∣ 6300)
    omega
  have h7 (Q : Sylow 7 G) := actual_incidence_conditions 4 (by decide : 2 < 6300) hG
    (by decide : 6300 = 7 * 900) (by decide) hns Q
  have hN7 (Q : Sylow 7 G) : ¬ 5 ∣ Nat.card (normalizer (Q : Set G)) := by
    have ht : ∀ d ∈ socleFactoredDivisors 900, primeSylowIncidenceConditions 4 6300 7 d → ¬ 5 ∣ 6300 / d := by decide +kernel
    rw [socleFactoredDivisors_eq] at ht
    rw [(h7 Q).2.1]
    exact ht _ (h7 Q).2.2.1 (h7 Q).2.2.2
  have hP : Nat.card P = 25 ∧ P.index = 252 := sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) hG (by decide)
  let R := zpowers x
  have hR : Nat.card R = 7 := (Nat.card_zpowers x).trans hx
  have hpg : IsPGroup 7 R := IsPGroup.of_card (n := 1) (by rwa [pow_one])
  let Qx := hpg.toSylow (show ¬ 7 ∣ R.index by rw [index_eq_card_div, hR, hG]; decide)
  have hN5 : x ∉ normalizer (P : Set G) := by
    intro hh
    let f := P.toSubgroup.normalizerMonoidHom
    let y : normalizer (P : Set G) := ⟨x, hh⟩
    have hy : orderOf y = 7 := (Subgroup.orderOf_coe y).symm.trans hx
    have hf : f y = 1 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
      (by decide : Nat.Coprime 7 480) (hy ▸ orderOf_map_dvd f y)
      ((orderOf_dvd_natCard (f y)).trans (card_mulAut_prime_square_dvd Nat.prime_five hP.1)))
    have hm : y ∈ P.toSubgroup.normalizerMonoidHom.ker := MonoidHom.mem_ker.mpr hf
    rw [normalizerMonoidHom_ker] at hm
    have hRP : R ≤ centralizer (P : Set G) := zpowers_le.mpr hm
    have hpN : P.toSubgroup ≤ normalizer (Qx : Set G) := (le_centralizer_iff.mp hRP).trans (centralizer_le_normalizer _)
    exact hN7 Qx ((by decide : 5 ∣ 25).trans (hP.1 ▸ card_dvd_of_le hpN))
  let K := P.toSubgroup ⊔ zpowers x
  by_contra hne
  have hpK : P.toSubgroup ≤ K := le_sup_left
  have h7K : 7 ∣ Nat.card K := hx ▸ K.orderOf_dvd_natCard ((show zpowers x ≤ K from le_sup_right) (mem_zpowers x))
  have h25K : 25 ∣ Nat.card K := hP.1 ▸ card_dvd_of_le hpK
  have hcore := (IsSimpleGroup.eq_bot_or_eq_top_of_normal K.normalCore).resolve_right
    (fun he => hne (top_le_iff.mp (he ▸ K.normalCore_le)))
  have hf := card_core_quotient_dvd_factorial K
  rw [← index_eq_card, hcore, index_bot, hG, K.index_eq_card_div, hG] at hf
  have hlt := (card_lt_of_lt (lt_top_iff_ne_top.mpr (show K ≠ ⊤ from hne))).trans_eq (card_top.trans hG)
  have htest : ∀ k ∈ socleFactoredDivisors 6300, k < 6300 → 25 ∣ k → 7 ∣ k →
      (6300 / k ≤ 32 → 6300 ∣ (6300 / k).factorial) → k = 175 ∨ k = 350 ∨ k = 525 := by decide +kernel
  have hc := htest _ (socleFactoredDivisors_eq 6300 ▸ Nat.mem_divisors.mpr ⟨hG ▸ K.card_subgroup_dvd_card, by decide⟩) hlt h25K h7K (fun _ => hf)
  rcases or_assoc.mpr hc with hh | hh
  · let V := P.subtype hpK
    have hV : Nat.card V = 25 := (Nat.card_congr (subgroupOfEquivOfLe hpK).toEquiv).trans hP.1
    have hd := V.card_dvd_index
    rw [Subgroup.index_eq_card_div, hV] at hd
    have hv : Nat.card (Sylow 5 K) = 1 := by
      have ht : ∀ k ∈ ({175,350} : Finset ℕ), ∀ d ∈ socleFactoredDivisors (k / 25),
        d ≡ 1 [MOD 5] → d = 1 := by decide +kernel
      have hm : Nat.card K ∈ ({175,350} : Finset ℕ) := by rcases hh with he | he <;> simp [he]
      have hpos : Nat.card K / 25 ≠ 0 := by rcases hh with h | h <;> rw [h] <;> decide
      exact ht _ hm _ (socleFactoredDivisors_eq _ ▸ Nat.mem_divisors.mpr ⟨hd, hpos⟩) (card_sylow_modEq_one 5 K)
    let : Subsingleton (Sylow 5 K) := Finite.card_le_one_iff_subsingleton.mp hv.le
    have hKN : K ≤ normalizer (P : Set G) := (normal_subgroupOf_iff_le_normalizer hpK).mp V.normal_of_subsingleton
    exact hN5 (hKN ((show zpowers x ≤ K from le_sup_right) (mem_zpowers x)))
  · let Q := Qx
    have hQK : Q.toSubgroup ≤ K := le_sup_right
    let V := Q.subtype hQK
    have hV : Nat.card V = 7 := (Nat.card_congr (subgroupOfEquivOfLe hQK).toEquiv).trans (h7 Q).1
    have hd := V.card_dvd_index
    rw [Subgroup.index_eq_card_div, hV, hh] at hd
    have ht : ∀ d ∈ socleFactoredDivisors 75, d ≡ 1 [MOD 7] → 5 ∣ 525 / d := by decide +kernel
    have hs := ht _ (socleFactoredDivisors_eq 75 ▸ Nat.mem_divisors.mpr ⟨hd, by decide⟩) (card_sylow_modEq_one 7 K)
    have hprod := (normalizer (V : Set K)).card_mul_index
    rw [← V.card_eq_index_normalizer, hh] at hprod
    have hz : 5 ∣ Nat.card (normalizer (V : Set K)) := by rwa [← hprod, Nat.mul_div_cancel _ Nat.card_pos] at hs
    let B := normalizer (Q : Set G) ⊓ K
    change 5 ∣ Nat.card (normalizer (Q.toSubgroup.subgroupOf K : Set K)) at hz
    rw [← subgroupOf_normalizer_eq hQK] at hz
    change 5 ∣ Nat.card ((normalizer (Q : Set G)).subgroupOf K) at hz
    rw [← inf_subgroupOf_right (normalizer (Q : Set G)) K,
      Nat.card_congr (subgroupOfEquivOfLe (show B ≤ K from inf_le_right)).toEquiv] at hz
    exact hN7 Q (hz.trans (card_dvd_of_le (show B ≤ normalizer (Q : Set G) from inf_le_left)))

end Erdos1160.SeedThirteen
