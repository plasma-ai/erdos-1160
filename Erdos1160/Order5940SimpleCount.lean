module

public import Erdos1160.PrimeLineNormalizer
public import Erdos1160.IndexFiveMarkedSimpleCounts
public import Erdos1160.SylowMarkedTwoGenerators
import all Erdos1160.Order1980SylowEleven
import all Erdos1160.PrimeSylowNormalizerIncidence

@[expose] public section

open Subgroup Finset Equiv

namespace Erdos1160.SeedThirteen

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem exists_faithful_action_of_simple_order5940 (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 5940) : ∃ f : G →* Perm (Fin 15), Function.Injective f := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hns : ¬ Group.IsSolvable G := by
    intro hh
    let : IsMulCommutative G := isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr hh)
    have hp : (Nat.card G).Prime := IsSimpleGroup.prime_card
    rw [hG] at hp
    have he := (Nat.dvd_prime hp).mp (by decide : 2 ∣ 5940)
    omega
  let P : Sylow 11 G := default
  let N := normalizer (P : Set G)
  have h11 := actual_incidence_conditions 4 (by decide : 2 < 5940) hG
    (by decide : 5940 = 11 * 540) (by decide) hns P
  have ht : ∀ d ∈ socleFactoredDivisors 540, primeSylowIncidenceConditions 4 5940 11 d → d = 45 := by decide +kernel
  rw [socleFactoredDivisors_eq] at ht
  have hN : Nat.card N = 132 := by
    change Nat.card (normalizer (P : Set G)) = 132
    rw [h11.2.1, ht _ h11.2.2.1 h11.2.2.2]
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := N) 3 (hN ▸ (by decide : 3 ∣ 132))
  let L := zpowers (x : G)
  have hL : Nat.card L = 3 := (Nat.card_zpowers _).trans ((Subgroup.orderOf_coe x).trans hx)
  have hLN : L ≤ N := zpowers_le.mpr x.property
  have hC : L ≤ centralizer (P : Set G) :=
    le_centralizer_of_coprime_prime_normalizer P.toSubgroup L h11.1 hLN (hL ▸ (by decide : Nat.Coprime 3 (11 - 1)))
  let H := normalizer (L : Set G)
  have hPH : P.toSubgroup ≤ H := (le_centralizer_iff.mp hC).trans (centralizer_le_normalizer _)
  have hproper : H ≠ ⊤ := by
    intro he
    let : L.Normal := normalizer_eq_top_iff.mp he
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal L with h | h
    · rw [h, card_bot] at hL
      contradiction
    · rw [h, card_top, hG] at hL
      contradiction
  have hL3 : IsPGroup 3 L := IsPGroup.of_card (n := 1) (by rwa [pow_one])
  obtain ⟨T, hLT⟩ := hL3.exists_le_sylow
  let U := L.subgroupOf T.toSubgroup
  have hU : Nat.card U = 3 := (Nat.card_congr (subgroupOfEquivOfLe hLT).toEquiv).trans hL
  have hT : Nat.card T = 27 := (sylow_card_index_of_card_eq_prime_pow_mul T (a := 3) (k := 220) hG (by decide)).1
  have hut : U < ⊤ := lt_top_iff_ne_top.mpr (fun he => by rw [he, card_top, hT] at hU; contradiction)
  let : Group.IsNilpotent T := T.isPGroup'.isNilpotent
  have hlt := card_lt_of_lt (Group.normalizerCondition_of_isNilpotent U hut)
  have hdiv := (normalizer (U : Set T)).card_subgroup_dvd_card
  rw [hU] at hlt
  rw [hT] at hdiv
  have htest : ∀ d ∈ socleFactoredDivisors 27, 3 < d → 9 ∣ d := by decide +kernel
  have h9 := htest _ (socleFactoredDivisors_eq 27 ▸ Nat.mem_divisors.mpr ⟨hdiv, by decide⟩) hlt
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
  have hkN : Nat.card K ∣ 132 := hN ▸ card_dvd_of_le (show K ≤ N from inf_le_left)
  have hb : Nat.card (Sylow 11 H) ≠ 1 := by
    intro hh
    rw [hh, Nat.mul_one] at he
    exact (by decide : ¬ 9 ∣ 132) (h9H.trans (he ▸ hkN))
  have hmod := card_sylow_modEq_one 11 H
  change Nat.card (Sylow 11 H) % 11 = 1 at hmod
  have hb12 : 12 ≤ Nat.card (Sylow 11 H) := by omega
  have h11K : 11 ∣ Nat.card K := h11.1 ▸ card_dvd_of_le (show P.toSubgroup ≤ K from le_inf P.toSubgroup.le_normalizer hPH)
  have h3K : 3 ∣ Nat.card K := hL ▸ card_dvd_of_le (show L ≤ K from le_inf hLN L.le_normalizer)
  have h33 := Nat.le_of_dvd Nat.card_pos ((by decide : Nat.Coprime 3 11).mul_dvd_of_dvd_of_dvd h3K h11K)
  have hh := (Nat.mul_le_mul h33 hb12).trans_eq he
  have hi := (Nat.mul_le_mul_right H.index hh).trans_eq (H.card_mul_index.trans hG)
  exact exists_embedding_perm_of_le (d := H.index) (by omega)
    (exists_embedding_of_simple_subgroup_index H hproper rfl)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem gWith_order5940_simple_le : gWith (fun G => IsSimpleGroup G) 5940 ≤ 24535299769344000000 := by
  have hperm : Nat.card {z : Perm (Fin 15) // orderOf z = 11} ≤ 4953312000 := by
    have h := card_prime_order_permutations_le_type_sum (d := 15) (by decide : Nat.Prime 11)
    simp_rw [Perm.card_of_cycleType, Fintype.card_fin] at h
    exact h.trans (by decide +kernel)
  apply (gWith_simple_le_marked_sylow_two_generators (A := Perm (Fin 15)) (p := 11) (q := 11) (u := 11)
    (by decide) (by decide) (by decide) ?_ ?_ ?_ (fun G hi hG => @exists_faithful_action_of_simple_order5940 G hi hG)).trans
  · exact (Nat.pow_le_pow_left hperm 2).trans (by decide)
  · intro G hG P
    let : Fact (Nat.Prime 11) := ⟨by decide⟩
    exact (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 540) hG (by decide)).1
  · rw [Nat.card_perm, Nat.card_fin]
    decide +kernel
  · rw [← socleFactoredDivisors_eq]
    decide +kernel

end Erdos1160.SeedThirteen
