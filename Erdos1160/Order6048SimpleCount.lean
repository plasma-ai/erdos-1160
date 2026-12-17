module

public import Erdos1160.Order6048KleinOvergroup
public import Erdos1160.Order6048PointedCount
import Erdos1160.SharedSylowPrimeIndex

@[expose] public section

open Subgroup Equiv MulAction

namespace Erdos1160.SeedThirteen

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem order6048_simple_cover (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 6048) :
    Order6048SmallAction G ∨ Order6048Pointed28 G := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have hP (P : Sylow 3 G) : Nat.card P = 27 ∧ P.index = 224 := sylow_card_index_of_card_eq_prime_pow_mul P (a := 3) hG (by decide)
  let P₀ : Sylow 3 G := default
  have hd : Nat.card (Sylow 3 G) ∣ 224 := (hP P₀).2 ▸ P₀.card_dvd_index
  have htest : ∀ d ∈ socleFactoredDivisors 224, d ≡ 1 [MOD 3] → d ≤ 16 ∨ d = 28 ∨ d = 112 := by decide +kernel
  rcases htest _ (socleFactoredDivisors_eq _ ▸ Nat.mem_divisors.mpr ⟨hd,by decide⟩) (card_sylow_modEq_one 3 G) with h | h | h
  · let A := normalizer (P₀ : Set G)
    have hA : A ≠ ⊤ := by
      intro he
      let : P₀.toSubgroup.Normal := normalizer_eq_top_iff.mp he
      have hh := (hP P₀).1
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal P₀.toSubgroup with he | he
      · rw [he, card_bot] at hh
        contradiction
      · rw [he, card_top, hG] at hh
        contradiction
    exact Or.inl ⟨inferInstance, exists_embedding_perm_of_le (show A.index ≤ 16 from P₀.card_eq_index_normalizer ▸ h)
      (exists_embedding_of_simple_subgroup_index A hA rfl)⟩
  · exact Or.inr (order6048_pointed_of_sylow_count G h)
  · obtain ⟨P, Q, hpq, hs⟩ := exists_shared_sylow_subgroup_of_count (p := 3) (u := 27) (v := 9)
      (fun P => (hP P).1) (by decide) (h ▸ (by decide : ¬ 3 ^ 2 ∣ 112 - 1)) (by decide +kernel)
    let L := P.toSubgroup ⊓ Q.toSubgroup
    let H := normalizer (L : Set G)
    have hL : Nat.card L = 9 := hs
    have hle (S : Sylow 3 G) (hS : L ≤ S) : S.toSubgroup ≤ H := by
      let B := L.subgroupOf S.toSubgroup
      have hB : Nat.card B = 9 := (Nat.card_congr (subgroupOfEquivOfLe hS).toEquiv).trans hL
      have hi : B.index = (Nat.card S).minFac := by
        rw [index_eq_card_div, hB, (hP S).1]
        decide +kernel
      exact (normal_subgroupOf_iff_le_normalizer hS).mp (normal_of_index_eq_minFac_card hi)
    have hPH := hle P inf_le_left
    have hQH := hle Q inf_le_right
    have hH : H ≠ ⊤ := by
      intro he
      let : L.Normal := normalizer_eq_top_iff.mp he
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal L with he | he
      · rw [he, card_bot] at hL
        contradiction
      · rw [he, card_top, hG] at hL
        contradiction
    let U := P.subtype hPH
    let V := Q.subtype hQH
    let : Nontrivial (Sylow 3 H) := ⟨⟨U,V, fun he => hpq (Sylow.subtype_injective he)⟩⟩
    have hcount : 1 < Nat.card (Sylow 3 H) := Finite.one_lt_card
    have hmod := card_sylow_modEq_one 3 H
    have hU : Nat.card U = 27 := (Nat.card_congr (subgroupOfEquivOfLe hPH).toEquiv).trans (hP P).1
    have hdiv := U.card_dvd_index
    rw [index_eq_card_div, hU] at hdiv
    have hbig : 108 ≤ Nat.card H := by
      have hh : 4 ≤ Nat.card (Sylow 3 H) := by
        have hz : 3 ∣ Nat.card (Sylow 3 H) - 1 := hmod.symm.dvd'
        omega
      have hidx := (Nat.le_of_dvd (Nat.pos_of_ne_zero U.toSubgroup.index_ne_zero_of_finite) U.card_dvd_index)
      have hm := U.toSubgroup.card_mul_index
      rw [hU] at hm
      omega
    have hnorm : Nat.card (normalizer (P : Set G)) = 54 := by
      have hh := (normalizer (P : Set G)).card_mul_index
      rw [← P.card_eq_index_normalizer, h, hG] at hh
      omega
    by_cases h216 : 216 ≤ Nat.card H
    · apply order6048_cover_of_large_subgroup G hG P H hH hPH h216
      intro hi
      have hprod := H.card_mul_index.trans hG
      rw [hi] at hprod
      have he : Nat.card H = 216 := by omega
      rw [he] at hdiv
      have hfour : Nat.card (Sylow 3 H) = 4 := by
        have ht : ∀ d ∈ socleFactoredDivisors 8, 1 < d → d ≡ 1 [MOD 3] → d = 4 := by decide +kernel
        exact ht _ (socleFactoredDivisors_eq _ ▸ Nat.mem_divisors.mpr ⟨hdiv,by decide⟩) hcount hmod
      have hpn := (normalizer (U : Set H)).card_mul_index
      rw [← U.card_eq_index_normalizer, hfour, he] at hpn
      let N := normalizer (P : Set G)
      have hc : Nat.card (N ⊓ H : Subgroup G) = 54 := by
        have hNH : Nat.card (N ⊓ H : Subgroup G) = Nat.card (N.subgroupOf H) := by
          rw [← inf_subgroupOf_right N H]
          exact (Nat.card_congr (subgroupOfEquivOfLe (show N ⊓ H ≤ H from inf_le_right)).toEquiv).symm
        rw [hNH]
        change Nat.card ((normalizer (P.toSubgroup : Set G)).subgroupOf H) = _
        rw [subgroupOf_normalizer_eq hPH]
        exact (show Nat.card (normalizer (U : Set H)) = 54 by omega)
      exact inf_eq_left.mp (eq_of_le_of_card_ge inf_le_left (hnorm.trans hc.symm).le)
    · have h27 := (hP P).1 ▸ card_dvd_of_le hPH
      have h7 : ¬ 7 ∣ Nat.card H := by
        intro ht
        obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' (G := H) 7 ht
        have hh := order6048_sylow_three_join_seven_eq_top G hG P x ((Subgroup.orderOf_coe x).trans hx)
        exact hH (top_le_iff.mp (hh ▸ sup_le hPH (zpowers_le.mpr x.property)))
      have hh : ∀ d ∈ socleFactoredDivisors 6048, 108 ≤ d → d < 216 → 27 ∣ d → ¬ 7 ∣ d → d = 108 := by decide +kernel
      have h108 := hh _ (socleFactoredDivisors_eq _ ▸ Nat.mem_divisors.mpr ⟨hG ▸ H.card_subgroup_dvd_card,by decide⟩)
        hbig (by omega) h27 h7
      rw [h108] at hdiv
      have ht : ∀ d ∈ socleFactoredDivisors 4, 1 < d → d ≡ 1 [MOD 3] → d = 4 := by decide +kernel
      have hfour := ht _ (socleFactoredDivisors_eq _ ▸ Nat.mem_divisors.mpr ⟨hdiv,by decide⟩) hcount hmod
      exact order6048_cover_of_shared_normalizer_108 G hG P H hPH h108 hnorm hfour

theorem gWith_order6048_simple_le :
    gWith (fun G => IsSimpleGroup G) 6048 ≤ 783557504099590347725722140 := by
  have hc : classesWith (fun G => IsSimpleGroup G) 6048 ⊆
      classesWith Order6048SmallAction 6048 ∪ classesWith Order6048Pointed28 6048 := by
    rintro _ ⟨G, ⟨hG, hsimple⟩, rfl⟩
    let : IsSimpleGroup G := hsimple
    rcases order6048_simple_cover G hG with ha | hb
    · exact Or.inl ⟨G, ⟨hG, ha⟩, rfl⟩
    · exact Or.inr ⟨G, ⟨hG, hb⟩, rfl⟩
  exact ((Set.ncard_le_ncard hc ((classesWith_finite _ _).union (classesWith_finite _ _))).trans
    (Set.ncard_union_le _ _)).trans (Nat.add_le_add gWith_order6048_small_action_le gWith_order6048_pointed_le)

end Erdos1160.SeedThirteen
