module

public import Erdos1160.Order9072MarkedAction
public import Erdos1160.Order8640And9072ProperCatalogue
import all Erdos1160.PrimeCubeQuotientCover
import Erdos1160.DihedralBinaryKernelCount
import all Erdos1160.Order2520MoverGeneration
import Erdos1160.Order4032InvolutionMovers
import Mathlib.GroupTheory.Perm.Cycle.PossibleTypes

/-! # Counting the simple groups of order 9072 by a maximal subgroup and an involution -/

@[expose] public section

open Equiv Subgroup

namespace Erdos1160.Order9072

open Order4536

private abbrev Mark (v : Ambient) := (Fin 2 → MarkNormalizer v) ⊕ Subgroup (ambientSylow v 2)

private noncomputable def model (v : Ambient) : Mark v → Subgroup Ambient
  | .inl a => (zpowers v ⊔ ambientSylow v 3) ⊔ (closure (Set.range a)).map (MarkNormalizer v).subtype
  | .inr B => zpowers v ⊔ B.map (ambientSylow v 2).subtype

private theorem mark_normalizer {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hG : Nat.card G = 9072) (hns : ¬ Group.IsSolvable G) (P : Sylow 7 G)
    (v : Ambient) (hv : v.cycleType = Multiset.replicate 4 7) :
    ∃ (F : G →* Ambient) (c : Mark v), Function.Injective F ∧ (normalizer (P : Set G)).map F = model v c := by
  classical
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let H := normalizer (P : Set G)
  obtain ⟨hP, hH, _⟩ := seven_structure hG hns P
  obtain ⟨f, hf, hp⟩ := normalized_action hG hns P v hv
  rcases hH with hH | hH
  · let U : Sylow 3 H := default
    let V := U.toSubgroup.map H.subtype
    have hVH : V ≤ H := Subgroup.map_subtype_le _
    have hU : Nat.card V = 9 := (Subgroup.card_map_of_injective H.subtype_injective).trans
      (sylow_card_index_of_card_eq_prime_pow_mul U (a := 2) (k := 28) hH (by decide)).1
    obtain ⟨F, hF, hPF, hV⟩ := normalize_sylow_mark P.toSubgroup H le_rfl v f hf hp U
    have hVF : V.map F = ambientSylow v 3 := eq_of_le_of_card_ge hV (by
      rw [Subgroup.card_map_of_injective hF, hU]; exact (ambientSylow_bounds v hv).2)
    let T : Sylow 2 H := default
    let W := T.toSubgroup.map H.subtype
    have hWH : W ≤ H := Subgroup.map_subtype_le _
    have hW : Nat.card W = 4 := (Subgroup.card_map_of_injective H.subtype_injective).trans
      (sylow_card_index_of_card_eq_prime_pow_mul T (a := 2) (k := 63) hH (by decide)).1
    let J := (P.toSubgroup ⊔ V) ⊔ W
    have hJ : J ≤ H := sup_le (sup_le P.le_normalizer hVH) hWH
    have hd7 : 7 ∣ Nat.card J := hP ▸ card_dvd_of_le (show P.toSubgroup ≤ J from le_sup_left.trans le_sup_left)
    have hd9 : 9 ∣ Nat.card J := hU ▸ card_dvd_of_le (show V ≤ J from le_sup_right.trans le_sup_left)
    have hd4 : 4 ∣ Nat.card J := hW ▸ card_dvd_of_le (show W ≤ J from le_sup_right)
    have hd63 : 63 ∣ Nat.card J := (by decide : Nat.Coprime 7 9).mul_dvd_of_dvd_of_dvd hd7 hd9
    have hd252 : 252 ∣ Nat.card J := (by decide : Nat.Coprime 63 4).mul_dvd_of_dvd_of_dvd hd63 hd4
    have he : J = H := eq_of_le_of_card_ge hJ (hH ▸ Nat.le_of_dvd Nat.card_pos hd252)
    have hFM : H.map F ≤ MarkNormalizer v := by
      change H.map F ≤ normalizer (zpowers v : Set Ambient)
      rw [← hPF]; exact le_normalizer_map F
    have hw : W.map F ≤ MarkNormalizer v := (map_mono hWH).trans hFM
    let B := (W.map F).subgroupOf (MarkNormalizer v)
    have hB : Nat.card B = 4 := (Nat.card_congr (subgroupOfEquivOfLe hw).toEquiv).trans
      ((card_map_of_injective hF).trans hW)
    obtain ⟨a, ha⟩ := exists_tuple_subgroup_of_rank_le B (rank_le_of_card_two_pow B (a := 2) hB)
    refine ⟨F, .inl a, hF, ?_⟩
    change H.map F = (zpowers v ⊔ ambientSylow v 3) ⊔ (closure (Set.range a)).map (MarkNormalizer v).subtype
    rw [← he]; change ((P.toSubgroup ⊔ V) ⊔ W).map F = _
    rw [Subgroup.map_sup, Subgroup.map_sup, hPF, hVF, ha, map_subgroupOf_eq_of_le hw]
  · let U : Sylow 2 H := default
    let V := U.toSubgroup.map H.subtype
    have hVH : V ≤ H := Subgroup.map_subtype_le _
    have hU : Nat.card V = 8 := (Subgroup.card_map_of_injective H.subtype_injective).trans
      (sylow_card_index_of_card_eq_prime_pow_mul U (a := 3) (k := 7) hH (by decide)).1
    obtain ⟨F, hF, hPF, hV⟩ := normalize_sylow_mark P.toSubgroup H le_rfl v f hf hp U
    let J := P.toSubgroup ⊔ V
    have hd7 : 7 ∣ Nat.card J := hP ▸ card_dvd_of_le (show P.toSubgroup ≤ J from le_sup_left)
    have hd8 : 8 ∣ Nat.card J := hU ▸ card_dvd_of_le (show V ≤ J from le_sup_right)
    have hd56 : 56 ∣ Nat.card J := (by decide : Nat.Coprime 7 8).mul_dvd_of_dvd_of_dvd hd7 hd8
    have he : J = H := eq_of_le_of_card_ge (sup_le P.le_normalizer hVH) (hH ▸ Nat.le_of_dvd Nat.card_pos hd56)
    let B := (V.map F).subgroupOf (ambientSylow v 2)
    refine ⟨F, .inr B, hF, ?_⟩
    change H.map F = zpowers v ⊔ B.map _
    rw [← he]; change (P.toSubgroup ⊔ V).map F = _
    rw [Subgroup.map_sup, hPF, Subgroup.subgroupOf_map_subtype, inf_eq_left.mpr hV]

private theorem mark_cover (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 9072)
    (hns : ¬ Group.IsSolvable G) (v : Ambient) (hv : v.cycleType = Multiset.replicate 4 7) :
    ∃ (c : Mark v) (t : Order4032.Involution), Nonempty (G ≃* ↥(model v c ⊔ zpowers t.val)) := by
  let P : Sylow 7 G := default
  let H := normalizer (P : Set G)
  obtain ⟨_, _, hH⟩ := seven_structure hG hns P
  change IsCoatom H at hH
  obtain ⟨F, c, hF, hmodel⟩ := mark_normalizer hG hns P v hv
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (by rw [hG]; decide)
  obtain ⟨u, hu, hout⟩ := Order2520.exists_involution_outside H hH.1 a ha
  have hgen : H ⊔ zpowers u = ⊤ := hH.2 _ (lt_of_le_of_ne le_sup_left fun h => hout (by
    rw [h]; exact (show zpowers u ≤ H ⊔ zpowers u from le_sup_right) (mem_zpowers u)))
  let t : Order4032.Involution := ⟨F u, by rw [← map_pow, ← hu, pow_orderOf_eq_one, map_one]⟩
  have hr : F.range = model v c ⊔ zpowers t.val := by
    rw [← Subgroup.map_top, ← hgen, Subgroup.map_sup, hmodel, MonoidHom.map_zpowers]
  exact ⟨c, t, ⟨(MonoidHom.ofInjective hF).trans (MulEquiv.subgroupCongr hr)⟩⟩

end Erdos1160.Order9072

namespace Erdos1160

open Order9072 Order4536 in
theorem gWith_order9072_nonabelian_simple_le :
    gWith (fun G => IsSimpleGroup G ∧ ¬ IsMulCommutative G) 9072 ≤ 2081326320837352436294975488 := by
  classical
  obtain ⟨v, hv⟩ := (Perm.exists_with_cycleType_iff (Fin 28) (m := Multiset.replicate 4 7)).mpr
    (by decide +kernel)
  let T := Mark v × Order4032.Involution
  let f (x : T) := cls (FiniteGrp.of ↥(model v x.1 ⊔ zpowers x.2.val))
  have hcov : classesWith (fun G => IsSimpleGroup G ∧ ¬ IsMulCommutative G) 9072 ⊆ Set.range f := by
    rintro _ ⟨G, ⟨hG, hs, hn⟩, rfl⟩
    let : IsSimpleGroup G := hs
    have hns : ¬ Group.IsSolvable G := fun h => hn ⟨⟨(IsSimpleGroup.comm_iff_isSolvable (G := G)).mpr h⟩⟩
    obtain ⟨c, t, he⟩ := mark_cover G hG hns v hv
    exact ⟨⟨c, t⟩, ((cls_eq_iff G _).mpr he).symm⟩
  have hm : Nat.card (MarkNormalizer v) ≤ 345744 := Nat.le_of_dvd (by decide) (normalizer_card_dvd v hv)
  have hb : Nat.card (Subgroup (ambientSylow v 2)) ≤ 65536 :=
    (card_subgroup_le_powerset _).trans ((Nat.pow_le_pow_right (by decide : 0 < 2) (ambientSylow_bounds v hv).1).trans_eq (by decide))
  have ht : Nat.card T ≤ 2081326320837352436294975488 := by
    rw [Nat.card_prod, show Nat.card (Mark v) = _ from Nat.card_sum, Nat.card_fun, Nat.card_fin]
    exact Nat.mul_le_mul (Nat.add_le_add (Nat.pow_le_pow_left hm 2) hb) Order4032.card_involution_le
  exact (Set.ncard_le_ncard hcov (Set.finite_range _)).trans
    ((Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective).trans ht)

theorem SeedFourteen.nonsolvable_order9072_le :
    gWith (fun G => ¬ Group.IsSolvable G) 9072 ≤ 3452950284474440524787977066048 := by
  have hs : gWith (fun G => IsSimpleGroup G) 9072 ≤ gWith (fun G => IsSimpleGroup G ∧ ¬ IsMulCommutative G) 9072 := by
    apply Higman.gWith_le_of_order_cover
    intro G hG hi
    let : IsSimpleGroup G := hi
    refine ⟨hi, fun hc => ?_⟩
    let : IsMulCommutative G := hc
    have hh := IsSimpleGroup.prime_card (α := G)
    rw [hG] at hh
    rcases (Nat.dvd_prime hh).mp (by decide : 2 ∣ 9072) with h | h <;> omega
  exact nonsolvable_le_simple_add_9072.trans (Nat.add_le_add_right (hs.trans gWith_order9072_nonabelian_simple_le) _)

end Erdos1160

#print axioms Erdos1160.SeedFourteen.nonsolvable_order9072_le
