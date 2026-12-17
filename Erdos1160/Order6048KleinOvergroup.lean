module

public import Erdos1160.Order6048PointedCosets
import Erdos1160.OrderOneHundredEightNormalKlein
import Erdos1160.OrderFourAutomorphismInvolutions

@[expose] public section

open Subgroup Equiv MulAction

namespace Erdos1160.SeedThirteen

set_option maxHeartbeats 800000 in
theorem order6048_cover_of_shared_normalizer_108 (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 6048) (P : Sylow 3 G) (H : Subgroup G) (hPH : P.toSubgroup ≤ H)
    (hH : Nat.card H = 108) (hA : Nat.card (normalizer (P : Set G)) = 54)
    (hfour : Nat.card (Sylow 3 H) = 4) :
    Order6048SmallAction G ∨ Order6048Pointed28 G := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hP : Nat.card P = 27 := (sylow_card_index_of_card_eq_prime_pow_mul P (a := 3) (k := 224) hG (by decide)).1
  let U := P.subtype hPH
  have hU : Nat.card U = 27 := (Nat.card_congr (subgroupOfEquivOfLe hPH).toEquiv).trans hP
  have hn : ¬ ∃ N : Subgroup H, N.Normal ∧ Nat.card N = 27 := by
    rintro ⟨B, hnB, hb⟩
    let V := (IsPGroup.of_card (p := 3) (n := 3) hb).toSylow
      (show ¬ 3 ∣ B.index by rw [index_eq_card_div, hb, hH]; decide)
    have hnorm : (V : Subgroup H).Normal := hnB
    let : Unique (Sylow 3 H) := V.unique_of_normal hnorm
    have h := Finite.card_le_one_iff_subsingleton.mpr (inferInstance : Subsingleton (Sylow 3 H))
    omega
  obtain ⟨V, hVn, hV, _⟩ := order_one_hundred_eight_normal_klein_of_nonnormal_three hH hn
  let : V.Normal := hVn
  let A := normalizer (P : Set G)
  let j := Subgroup.inclusion P.toSubgroup.le_normalizer
  let f := (MulAut.conjNormal (H := V)).comp (Subgroup.inclusion hPH)
  let T := f.ker.map j
  let D := T.normalCore.map A.subtype
  let M := normalizer (D : Set G)
  have hr : Nat.card f.range ∣ 6 := f.range.card_subgroup_dvd_card.trans (card_mulAut_order_four_dvd_six hV)
  have hprod := (card_ker_mul_card_range f).trans hP
  have h27r : Nat.card f.range ∣ 27 := ⟨Nat.card f.ker, hprod.symm.trans (Nat.mul_comm _ _)⟩
  have hr3 : Nat.card f.range ≤ 3 := Nat.le_of_dvd (by decide : 0 < Nat.gcd 6 27) (Nat.dvd_gcd hr h27r)
  have hT : 9 ≤ Nat.card T := by
    rw [show Nat.card T = Nat.card f.ker from card_map_of_injective (Subgroup.inclusion_injective _)]
    have h := (Nat.mul_le_mul_left (Nat.card f.ker) hr3)
    omega
  have hiT : T.index ≤ 6 := by
    have h := (Nat.mul_le_mul_right T.index hT).trans_eq (T.card_mul_index.trans hA)
    omega
  have hDn : T.normalCore ≠ ⊥ := by
    intro he
    have h := card_core_quotient_dvd_factorial T
    rw [← index_eq_card, he, index_bot] at h
    change Nat.card A ∣ T.index.factorial at h
    rw [show Nat.card A = 54 from hA] at h
    exact (by decide : ¬ 54 ∣ Nat.factorial 6) (h.trans (Nat.factorial_dvd_factorial hiT))
  have hDA : D ≤ A := map_subtype_le _
  have hAM : A ≤ M := (normal_subgroupOf_iff_le_normalizer hDA).mp (by
    change ((T.normalCore.map A.subtype).comap A.subtype).Normal
    rw [comap_map_eq_self_of_injective A.subtype_injective]
    infer_instance)
  have hVC : V.map H.subtype ≤ centralizer (D : Set G) := by
    rintro _ ⟨v, hv, rfl⟩
    apply mem_centralizer_iff.mpr
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨a, ha, he⟩ := T.normalCore_le hz
    have he' : (a : G) = (z : G) := congrArg Subtype.val he
    change (z : G) * (v : G) = (v : G) * (z : G)
    rw [← he']
    have heq : f a = 1 := MonoidHom.mem_ker.mp ha
    have hh := DFunLike.congr_fun heq (⟨v,hv⟩ : V)
    have hc : (Subgroup.inclusion hPH a : H) * v * (Subgroup.inclusion hPH a : H)⁻¹ = v :=
      congrArg Subtype.val hh
    exact congrArg H.subtype (mul_inv_eq_iff_eq_mul.mp hc)
  have hc : U.toSubgroup.IsComplement' V := isComplement'_of_coprime
    (by rw [hU,hV,hH]) (by rw [hU,hV]; decide)
  have hsup := congrArg (fun B : Subgroup H => B.map H.subtype) hc.sup_eq_top
  rw [Subgroup.map_sup, Subgroup.map_top, Subgroup.range_subtype] at hsup
  have hUmap : U.toSubgroup.map H.subtype = P.toSubgroup := map_subgroupOf_eq_of_le hPH
  rw [hUmap] at hsup
  have hHM : H ≤ M := hsup ▸ sup_le (P.toSubgroup.le_normalizer.trans hAM) (hVC.trans (centralizer_le_normalizer _))
  have hD : D ≠ ⊥ := by
    intro he
    exact hDn ((T.normalCore.map_eq_bot_iff_of_injective A.subtype_injective).mp he)
  have hM : M ≠ ⊤ := by
    intro he
    let : D.Normal := normalizer_eq_top_iff.mp he
    have ht := (IsSimpleGroup.eq_bot_or_eq_top_of_normal D).resolve_left hD
    have h := card_le_of_le hDA
    rw [ht, card_top, hG, hA] at h
    omega
  have hAH : ¬ A ≤ H := by
    intro hle
    have hn := (normalizer (U : Set H)).card_mul_index
    rw [← U.card_eq_index_normalizer, hfour, hH] at hn
    have he : Nat.card (normalizer (U : Set H)) = Nat.card A := by
      change Nat.card (normalizer (P.toSubgroup.subgroupOf H : Set H)) = Nat.card A
      rw [← subgroupOf_normalizer_eq hPH]
      exact Nat.card_congr (subgroupOfEquivOfLe hle).toEquiv
    rw [he,hA] at hn
    contradiction
  have hproper : H < M := lt_of_le_of_ne hHM (fun h => hAH (h ▸ hAM))
  have hbig : 216 ≤ Nat.card M := by
    have hh := hH ▸ card_dvd_of_le hHM
    obtain ⟨k,hk⟩ := (show 108 ∣ Nat.card M from hh)
    have hl := card_lt_of_lt hproper
    rw [hH,hk] at hl
    omega
  exact order6048_cover_of_large_subgroup G hG P M hM (P.toSubgroup.le_normalizer.trans hAM) hbig (fun _ => hAM)

end Erdos1160.SeedThirteen
