module

public import Erdos1160.Order1680SimpleNormalizers
public import Erdos1160.PrimeSylowNormalizerIncidence
import all Erdos1160.PrimeSylowNormalizerIncidence

/-! # The Sylow-thirteen normalizer at order 11232 -/

@[expose] public section

open Equiv Subgroup

namespace Erdos1160.Order11232

local instance order11232ActionPrimeThirteen : Fact (Nat.Prime 13) := ⟨by decide⟩

theorem thirteen_structure {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hG : Nat.card G = 11232) (hns : ¬ Group.IsSolvable G) (P : Sylow 13 G) :
    Nat.card P = 13 ∧ Nat.card (normalizer (P : Set G)) = 78 ∧ IsCoatom (normalizer (P : Set G)) := by
  obtain ⟨hp, hn, hd, ht⟩ := actual_incidence_conditions (a := 864) 5 (by decide : 2 < 11232) hG (by decide) (by decide) hns P
  have test : ∀ r ∈ (864 : ℕ).divisors, primeSylowIncidenceConditions 5 11232 13 r → r = 144 := by decide +kernel
  have hr := test _ hd ht
  let N := normalizer (P : Set G)
  have hN : Nat.card N = 78 := by simpa only [hr] using hn
  refine ⟨hp, hN, ?_⟩
  change IsCoatom N
  refine ⟨fun h => (by rw [h, card_top, hG] at hN; omega), ?_⟩
  intro M hlt
  by_contra hproper
  have hNM : N ≤ M := hlt.le
  have hPM := P.le_normalizer.trans hNM
  let R := P.subtype hPM
  have hRN : normalizer (R : Set M) = N.subgroupOf M := (subgroupOf_normalizer_eq hPM).symm
  have hNc : Nat.card (normalizer (R : Set M)) = 78 := by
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

private theorem false_of_centralizer {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hG : Nat.card G = 11232) (P : Sylow 13 G) (hP : Nat.card P = 13)
    (hN : Nat.card (normalizer (P : Set G)) = 78) (hm : IsCoatom (normalizer (P : Set G)))
    (q t : ℕ) [Fact q.Prime] (hq : q = 2 ∨ q = 3)
    (hc : Nat.card (centralizer (P : Set G)) = 13 * q)
    (ht : ∀ T : Sylow q G, Nat.card T = t)
    (hqt : q < t) (htest : ∀ v ∈ t.divisors, q < v → ¬ v ∣ 78) : False := by
  let C := centralizer (P : Set G)
  let N := normalizer (P : Set G)
  let U := P.toSubgroup.subgroupOf C
  let : IsCyclic P := isCyclic_of_prime_card hP
  have hPC : P.toSubgroup ≤ C := le_centralizer_iff_isMulCommutative.mpr inferInstance
  have hu : Nat.card U = 13 := (Nat.card_congr (subgroupOfEquivOfLe hPC).toEquiv).trans hP
  have huc : U ≤ center C := by
    intro z hz
    apply mem_center_iff.mpr
    intro y
    exact Subtype.ext (mem_centralizer_iff.mp y.property z.val hz).symm
  let : U.Normal := normal_of_le_center huc
  have hidx := U.card_mul_index
  change Nat.card U * U.index = Nat.card (centralizer (P : Set G)) at hidx
  rw [hu,hc] at hidx
  have hquot : Nat.card (C ⧸ U) = q := by rw [← U.index_eq_card]; omega
  let : IsCyclic (C ⧸ U) := isCyclic_of_prime_card hquot
  let : IsMulCommutative C := (QuotientGroup.mk' U).isMulCommutative_of_isCyclic_of_ker_le_center
    (by rw [QuotientGroup.ker_mk']; exact huc)
  let K := P.toSubgroup.normalizerMonoidHom.ker
  have hk : K = C.subgroupOf N := normalizerMonoidHom_ker _
  let : IsMulCommutative K := hk ▸ inferInstanceAs (IsMulCommutative (C.subgroupOf N))
  have hK : Nat.card K = 13 * q := by
    rw [hk]
    exact (Nat.card_congr (subgroupOfEquivOfLe (show C ≤ N from centralizer_le_normalizer _)).toEquiv).trans hc
  let R : Sylow q K := default
  have hr : Nat.card R = q := by
    rw [Sylow.card_eq_multiplicity,hK]
    rcases hq with h | h <;> rw [h] <;> decide +kernel
  let : R.toSubgroup.Characteristic := R.characteristic_of_normal inferInstance
  let V := R.toSubgroup.map K.subtype
  let : V.Normal := inferInstanceAs ((R.toSubgroup.map K.subtype).Normal)
  let W := V.map N.subtype
  have hW : Nat.card W = q := (card_map_of_injective N.subtype_injective).trans
    ((card_map_of_injective K.subtype_injective).trans hr)
  have hWN : W ≤ N := map_subtype_le V
  have hNW : N ≤ normalizer (W : Set G) := by
    apply (normal_subgroupOf_iff_le_normalizer hWN).mp
    change ((V.map N.subtype).comap N.subtype).Normal
    rw [comap_map_eq_self_of_injective N.subtype_injective]
    infer_instance
  have hwproper : normalizer (W : Set G) ≠ ⊤ := by
    intro he
    let : W.Normal := normalizer_eq_top_iff.mp he
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal W with hb | hb
    · rw [hb,card_bot] at hW; omega
    · rw [hb,card_top,hG] at hW; omega
  have hWeq : N = normalizer (W : Set G) := hNW.eq_of_not_lt (fun h => hwproper (hm.2 _ h))
  have hwq : IsPGroup q W := IsPGroup.of_card (n := 1) (by rwa [pow_one])
  obtain ⟨T, hWT⟩ := hwq.exists_le_sylow
  let B := W.subgroupOf T.toSubgroup
  have hb : Nat.card B = q := (Nat.card_congr (subgroupOfEquivOfLe hWT).toEquiv).trans hW
  have hbtop : B < ⊤ := lt_top_iff_ne_top.mpr (fun h => by rw [h,card_top,ht] at hb; omega)
  let : Group.IsNilpotent T := T.isPGroup'.isNilpotent
  have hlt := card_lt_of_lt (Group.normalizerCondition_of_isNilpotent B hbtop)
  rw [hb] at hlt
  have hd := (normalizer (B : Set T)).card_subgroup_dvd_card
  rw [ht] at hd
  have hv := htest _ (Nat.mem_divisors.mpr ⟨hd,by omega⟩) hlt
  apply hv
  change Nat.card (normalizer (W.subgroupOf T.toSubgroup : Set T)) ∣ 78
  rw [← subgroupOf_normalizer_eq hWT,← hWeq,← hN]
  let D := N ⊓ T.toSubgroup
  have hD : N.subgroupOf T.toSubgroup = D.subgroupOf T.toSubgroup := (inf_subgroupOf_right _ _).symm
  rw [hD,Nat.card_congr (subgroupOfEquivOfLe (show D ≤ T.toSubgroup from inf_le_right)).toEquiv]
  exact card_dvd_of_le (show D ≤ N from inf_le_left)

theorem thirteen_centralizer {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hG : Nat.card G = 11232) (hns : ¬ Group.IsSolvable G) (P : Sylow 13 G) :
    Nat.card (centralizer (P : Set G)) = 13 := by
  obtain ⟨hp,hn,hm⟩ := thirteen_structure hG hns P
  obtain ⟨hprod,hd,hgt⟩ := order1680_prime_sylow_centralizer_arithmetic hns P hp
  rw [hn] at hprod
  have hc : ∀ c ∈ (78 : ℕ).divisors, ∀ r ∈ (12 : ℕ).divisors,
      1 < r → c * r = 78 → c = 26 ∨ c = 39 ∨ c = 13 := by decide +kernel
  rcases hc _ (Nat.mem_divisors.mpr ⟨⟨_,hprod.symm⟩,by decide⟩)
      _ (Nat.mem_divisors.mpr ⟨hd,by decide⟩) hgt hprod with h | h | h
  · exact (false_of_centralizer hG P hp hn hm 2 32 (Or.inl rfl) h
      (fun T => (sylow_card_index_of_card_eq_prime_pow_mul T (a := 5) (k := 351) hG (by decide)).1)
      (by decide) (by decide +kernel)).elim
  · let : Fact (Nat.Prime 3) := ⟨by decide⟩
    exact (false_of_centralizer hG P hp hn hm 3 27 (Or.inr rfl) h
      (fun T => (sylow_card_index_of_card_eq_prime_pow_mul T (a := 3) (k := 416) hG (by decide)).1)
      (by decide) (by decide +kernel)).elim
  · exact h

end Erdos1160.Order11232
