module

public import Erdos1160.OrderThreeHundredTwentyFourCubeOneBound
import Erdos1160.Order5940SimpleCount

/-! # The normal ternary kernel of a maximal order-324 stabilizer -/

@[expose] public section

open Subgroup

namespace Erdos1160.Order12960

theorem no_normal_four {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    (hg : Nat.card G = 12960) (H : Subgroup G) (hm : IsCoatom H) (hh : Nat.card H = 324)
    (V : Subgroup H) (hn : V.Normal) (hv : Nat.card V = 4) : False := by
  classical
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  let K := V.map H.subtype
  have hk : Nat.card K = 4 := (card_map_of_injective H.subtype_injective).trans hv
  have hkh : K ≤ H := map_subtype_le V
  have hHN : H ≤ normalizer (K : Set G) := by
    apply (normal_subgroupOf_iff_le_normalizer hkh).mp
    change ((V.map H.subtype).comap H.subtype).Normal
    rw [comap_map_eq_self_of_injective H.subtype_injective]
    exact hn
  have he : normalizer (K : Set G) = H := by
    by_contra h
    have ht := hm.2 _ (lt_of_le_of_ne hHN (Ne.symm h))
    let : K.Normal := normalizer_eq_top_iff.mp ht
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal K with hb | htop
    · rw [hb, card_bot] at hk; contradiction
    · rw [htop, card_top, hg] at hk; contradiction
  obtain ⟨T, hKT⟩ := (IsPGroup.of_card (p := 2) (n := 2) hk).exists_le_sylow
  let U := K.subgroupOf T.toSubgroup
  have hu : Nat.card U = 4 := (Nat.card_congr (subgroupOfEquivOfLe hKT).toEquiv).trans hk
  have ht : Nat.card T = 32 :=
    (sylow_card_index_of_card_eq_prime_pow_mul T (a := 5) (k := 405) hg (by decide)).1
  have hup : U < ⊤ := lt_top_iff_ne_top.mpr (fun h => by rw [h, card_top, ht] at hu; contradiction)
  let : Group.IsNilpotent T := T.isPGroup'.isNilpotent
  have hlt := card_lt_of_lt (Group.normalizerCondition_of_isNilpotent U hup)
  have hd := (normalizer (U : Set T)).card_subgroup_dvd_card
  rw [hu] at hlt
  rw [ht] at hd
  have test : ∀ d ∈ (32 : ℕ).divisors, 4 < d → 8 ∣ d := by decide
  have h8 := test _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) hlt
  change 8 ∣ Nat.card (normalizer (K.subgroupOf T.toSubgroup : Set T)) at h8
  rw [← subgroupOf_normalizer_eq hKT, he] at h8
  let L := H ⊓ T.toSubgroup
  have hl : H.subgroupOf T.toSubgroup = L.subgroupOf T.toSubgroup := (inf_subgroupOf_right _ _).symm
  rw [hl, Nat.card_congr (subgroupOfEquivOfLe (show L ≤ T.toSubgroup from inf_le_right)).toEquiv] at h8
  have hf := h8.trans (card_dvd_of_le (show L ≤ H from inf_le_left))
  rw [hh] at hf
  exact (by decide : ¬ 8 ∣ 324) hf

theorem elementary_split_of_four_sylows {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hg : Nat.card G = 12960) (H : Subgroup G) (hm : IsCoatom H) (hh : Nat.card H = 324)
    (hc : Nat.card (Sylow 3 H) = 4) :
    HasSplitPresentation (FiniteGrp.of (Multiplicative (Fin 3 → ZMod 3)))
      (FiniteGrp.of (alternatingGroup (Fin 4))) (FiniteGrp.of H) := by
  let P : Sylow 3 H := default
  have hn : ¬ P.toSubgroup.Normal := by
    intro h
    let := Sylow.unique_of_normal P h
    have hl := Finite.card_le_one_iff_subsingleton.mpr (inferInstance : Subsingleton (Sylow 3 H))
    omega
  obtain ⟨f, hf, hk⟩ := order_three_hundred_twenty_four_of_nonnormal_three hh P hn
  rcases order_three_hundred_twenty_four_klein_or_elementary_split hh f hf hk with h | h
  · obtain ⟨V, hv, he, _⟩ := h
    exact (no_normal_four hg H hm hh V hv he).elim
  · exact h

end Erdos1160.Order12960
