module

public import Erdos1160.Order5940SimpleCount
public import Erdos1160.Order792Count
public import Erdos1160.OrderThreeHundredNinetySix
import all Erdos1160.PrimeSylowNormalizerIncidence
import all Erdos1160.Order1980SylowEleven

@[expose] public section

open Subgroup Finset Erdos1160.SeedThirteen

namespace Erdos1160.SeedFourteen

private theorem false_of_eleven_three_normalizer {G : FiniteGrp.{0}} [IsSimpleGroup G]
    {n b : ℕ} (hG : Nat.card G = n) (hn : 3 < n) (P : Sylow 11 G)
    (hP : Nat.card P = 11) (hN : Nat.card (normalizer (P : Set G)) = b)
    (h3 : 3 ∣ b) (hb₉ : ¬ 9 ∣ b)
    (hT : ∀ T : Sylow 3 G, ∃ u ∈ ({9, 27} : Finset ℕ), Nat.card T = u)
    (hcase : ∀ h ∈ socleFactoredDivisors n, 11 ≤ n / h → 9 ∣ h →
      ∀ k ∈ socleFactoredDivisors b, 33 ∣ k → k ∣ h → h / k % 11 = 1 →
        h = 396 ∨ h = 792) : False := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let N := normalizer (P : Set G)
  have hstep : ∀ u ∈ ({9, 27} : Finset ℕ), ∀ d ∈ socleFactoredDivisors u, 3 < d → 9 ∣ d := by
    decide +kernel
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := N) 3 (hN ▸ h3)
  let L := zpowers (x : G)
  have hL : Nat.card L = 3 := (Nat.card_zpowers _).trans ((Subgroup.orderOf_coe x).trans hx)
  have hLN : L ≤ N := zpowers_le.mpr x.property
  have hC : L ≤ centralizer (P : Set G) :=
    le_centralizer_of_coprime_prime_normalizer P.toSubgroup L hP hLN (hL ▸ (by decide : Nat.Coprime 3 (11 - 1)))
  let H := normalizer (L : Set G)
  have hPH : P.toSubgroup ≤ H := (le_centralizer_iff.mp hC).trans (centralizer_le_normalizer _)
  have hproper : H ≠ ⊤ := by
    intro he
    let : L.Normal := normalizer_eq_top_iff.mp he
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal L with h | h
    · rw [h, card_bot] at hL
      contradiction
    · rw [h, card_top, hG] at hL
      omega
  have hL3 : IsPGroup 3 L := IsPGroup.of_card (n := 1) (by rwa [pow_one])
  obtain ⟨T, hLT⟩ := hL3.exists_le_sylow
  let U := L.subgroupOf T.toSubgroup
  have hU : Nat.card U = 3 := (Nat.card_congr (subgroupOfEquivOfLe hLT).toEquiv).trans hL
  obtain ⟨u, hu, hT⟩ := hT T
  have hu' : u = 9 ∨ u = 27 := by simpa only [mem_insert, mem_singleton] using hu
  have hut : U < ⊤ := lt_top_iff_ne_top.mpr (fun he => by rw [he, card_top, hT] at hU; omega)
  let : Group.IsNilpotent T := T.isPGroup'.isNilpotent
  have hlt := card_lt_of_lt (Group.normalizerCondition_of_isNilpotent U hut)
  have hdiv := (normalizer (U : Set T)).card_subgroup_dvd_card
  rw [hU] at hlt
  rw [hT] at hdiv
  have h9 := hstep u hu _ (socleFactoredDivisors_eq _ ▸ Nat.mem_divisors.mpr
    ⟨hdiv, by omega⟩) hlt
  change 9 ∣ Nat.card (normalizer (L.subgroupOf T.toSubgroup : Set T)) at h9
  rw [← subgroupOf_normalizer_eq hLT] at h9
  let B := H ⊓ T.toSubgroup
  have hB : H.subgroupOf T.toSubgroup = B.subgroupOf T.toSubgroup := (inf_subgroupOf_right _ _).symm
  have h9H : 9 ∣ Nat.card H := by
    change 9 ∣ Nat.card (H.subgroupOf T.toSubgroup) at h9
    rw [hB, Nat.card_congr (subgroupOfEquivOfLe (show B ≤ T.toSubgroup from inf_le_right)).toEquiv] at h9
    exact h9.trans (card_dvd_of_le (show B ≤ H from inf_le_left))
  let V := P.subtype hPH
  let K := N ⊓ H
  have hK : normalizer (V : Set H) = K.subgroupOf H := by
    change normalizer (P.toSubgroup.subgroupOf H : Set H) = _
    rw [← subgroupOf_normalizer_eq hPH]
    exact (inf_subgroupOf_right _ _).symm
  have he := (normalizer (V : Set H)).card_mul_index
  rw [← V.card_eq_index_normalizer, hK, Nat.card_congr (subgroupOfEquivOfLe (show K ≤ H from inf_le_right)).toEquiv] at he
  have hkN : Nat.card K ∣ b := hN ▸ card_dvd_of_le (show K ≤ N from inf_le_left)
  have hb : Nat.card (Sylow 11 H) ≠ 1 := by
    intro hh
    rw [hh, Nat.mul_one] at he
    exact hb₉ (h9H.trans (he ▸ hkN))
  have hmod := card_sylow_modEq_one 11 H
  change Nat.card (Sylow 11 H) % 11 = 1 at hmod
  have h11K : 11 ∣ Nat.card K := hP ▸ card_dvd_of_le (show P.toSubgroup ≤ K from le_inf P.toSubgroup.le_normalizer hPH)
  have h3K : 3 ∣ Nat.card K := hL ▸ card_dvd_of_le (show L ≤ K from le_inf hLN L.le_normalizer)
  have h33 := (by decide : Nat.Coprime 3 11).mul_dvd_of_dvd_of_dvd h3K h11K
  have hcore := (IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore).resolve_right
    (fun h => hproper (top_le_iff.mp (h ▸ H.normalCore_le)))
  have hfac := card_core_quotient_dvd_factorial H
  rw [← Subgroup.index_eq_card, hcore, Subgroup.index_bot] at hfac
  have hi := (by decide : Nat.Prime 11).dvd_factorial.mp ((hP ▸ P.toSubgroup.card_subgroup_dvd_card).trans hfac)
  rw [H.index_eq_card_div, hG] at hi
  have hdk := card_dvd_of_le (show K ≤ H from inf_le_right)
  have hkdiv : Nat.card H / Nat.card K = Nat.card (Sylow 11 H) := by
    rw [← he, Nat.mul_div_cancel_left _ Nat.card_pos]
  have hcases := hcase _ (socleFactoredDivisors_eq _ ▸ Nat.mem_divisors.mpr
    ⟨hG ▸ H.card_subgroup_dvd_card, by omega⟩) hi h9H _
    (socleFactoredDivisors_eq _ ▸ Nat.mem_divisors.mpr ⟨hkN, by rw [← hN]; exact Nat.card_pos.ne'⟩)
    h33 hdk (hkdiv ▸ hmod)
  have hnormal : HasNormalPrime 11 (FiniteGrp.of H) := hcases.elim
    (fun he => order_three_hundred_ninety_six_has_normal_eleven (FiniteGrp.of H) he)
    (fun he => order792_has_normal_eleven (FiniteGrp.of H) he)
  obtain ⟨B, hB, hcard⟩ := hnormal
  have hpow : Nat.card B = 11 ^ (Nat.card H).factorization 11 := by
    change Nat.card B = 11 at hcard
    rcases hcases with h | h <;> rw [hcard,h] <;> decide +kernel
  let Q := Sylow.ofCard B hpow
  let : Unique (Sylow 11 H) := Q.unique_of_normal hB
  exact hb Nat.card_unique

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem false_of_simple_order_5940 (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 5940) (hns : ¬ Group.IsSolvable G) : False := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let P : Sylow 11 G := default
  have h := actual_incidence_conditions 5 (by decide : 2 < 5940) hG
    (by decide : 5940 = 11 * 540) (by decide) hns P
  have ht : ∀ d ∈ socleFactoredDivisors 540, primeSylowIncidenceConditions 5 5940 11 d →
      d = 45 := by decide +kernel
  rw [socleFactoredDivisors_eq] at ht
  have hc := ht _ h.2.2.1 h.2.2.2
  apply false_of_eleven_three_normalizer (b := 132) hG (by decide) P h.1
    (by rw [h.2.1, hc]) (by decide) (by decide)
  · intro T
    refine ⟨27, by decide, ?_⟩
    exact (sylow_card_index_of_card_eq_prime_pow_mul T (a := 3) (k := 220) hG (by decide)).1
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem false_of_simple_order_13860 (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 13860) (hns : ¬ Group.IsSolvable G) : False := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let P : Sylow 11 G := default
  have h := actual_incidence_conditions 5 (by decide : 2 < 13860) hG
    (by decide : 13860 = 11 * 1260) (by decide) hns P
  have ht : ∀ d ∈ socleFactoredDivisors 1260, primeSylowIncidenceConditions 5 13860 11 d →
      d = 210 := by decide +kernel
  rw [socleFactoredDivisors_eq] at ht
  have hc := ht _ h.2.2.1 h.2.2.2
  apply false_of_eleven_three_normalizer (b := 66) hG (by decide) P h.1
    (by rw [h.2.1, hc]) (by decide) (by decide)
  · intro T
    refine ⟨9, by decide, ?_⟩
    exact (sylow_card_index_of_card_eq_prime_pow_mul T (a := 2) (k := 1540) hG (by decide)).1
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem eleven_sylow_count_11880 (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 11880) (hns : ¬ Group.IsSolvable G) : Nat.card (Sylow 11 G) = 540 := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let P : Sylow 11 G := default
  have h := actual_incidence_conditions 5 (by decide : 2 < 11880) hG
    (by decide : 11880 = 11 * 1080) (by decide) hns P
  have ht : ∀ d ∈ socleFactoredDivisors 1080, primeSylowIncidenceConditions 5 11880 11 d →
      d = 45 ∨ d = 540 := by decide +kernel
  rw [socleFactoredDivisors_eq] at ht
  rcases ht _ h.2.2.1 h.2.2.2 with hc | hc
  · exfalso
    apply false_of_eleven_three_normalizer (b := 264) hG (by decide) P h.1
      (by rw [h.2.1, hc]) (by decide) (by decide)
    · intro T
      refine ⟨27, by decide, ?_⟩
      exact (sylow_card_index_of_card_eq_prime_pow_mul T (a := 3) (k := 440) hG (by decide)).1
    · decide +kernel
  · exact hc

end Erdos1160.SeedFourteen
