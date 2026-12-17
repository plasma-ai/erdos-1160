module

public import Erdos1160.Order13608SylowAction
import Erdos1160.SylowSubgroupInventory
import all Erdos1160.SeedFourteenSmallSylowActionCaps
import all Erdos1160.Order2520MoverGeneration
import Erdos1160.Order4032InvolutionMovers
import Mathlib.GroupTheory.Perm.Cycle.PossibleTypes

/-! # Counting the simple groups of order 13608 by a maximal subgroup and an involution -/

@[expose] public section

open Equiv Subgroup

namespace Erdos1160.Order13608

open Order4536

private abbrev FourMark (v : Ambient) := {B : Subgroup (ambientSylow v 2) // Nat.card B = 4}

private abbrev Mark (v : Ambient) := FourMark v × MarkNormalizer v

private noncomputable def model (v : Ambient) (c : Mark v) : Subgroup Ambient :=
  (zpowers v ⊔ c.1.val.map (ambientSylow v 2).subtype) ⊔ zpowers (c.2 : Ambient)

private theorem mark_normalizer {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hG : Nat.card G = 13608) (hns : ¬ Group.IsSolvable G) (P : Sylow 7 G)
    (v : Ambient) (hv : v.cycleType = Multiset.replicate 4 7) :
    ∃ (F : G →* Ambient) (c : Mark v), Function.Injective F ∧ (normalizer (P : Set G)).map F = model v c := by
  classical
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let H := normalizer (P : Set G)
  obtain ⟨hP, hH, _⟩ := Order13608.seven_structure hG hns P
  obtain ⟨f, hf, hp⟩ := Order13608.normalized_action hG P v hv
  let U : Sylow 2 H := default
  let V := U.toSubgroup.map H.subtype
  have hVH : V ≤ H := Subgroup.map_subtype_le _
  have hU : Nat.card V = 4 := (Subgroup.card_map_of_injective H.subtype_injective).trans
    (sylow_card_index_of_card_eq_prime_pow_mul U (a := 2) (k := 21) hH (by decide)).1
  obtain ⟨F, hF, hPF, hV⟩ := normalize_sylow_mark P.toSubgroup H le_rfl v f hf hp U
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := H) 3 (by rw [hH]; decide)
  have hac : Nat.card (zpowers (a : G)) = 3 := (Nat.card_zpowers _).trans ((Subgroup.orderOf_coe a).trans ha)
  let J := (P.toSubgroup ⊔ V) ⊔ zpowers (a : G)
  have hJ : J ≤ H := sup_le (sup_le P.le_normalizer hVH) (zpowers_le.mpr a.property)
  have hd7 : 7 ∣ Nat.card J := hP ▸ card_dvd_of_le (show P.toSubgroup ≤ J from le_sup_left.trans le_sup_left)
  have hd4 : 4 ∣ Nat.card J := hU ▸ card_dvd_of_le (show V ≤ J from le_sup_right.trans le_sup_left)
  have hd3 : 3 ∣ Nat.card J := hac ▸ card_dvd_of_le (show zpowers (a : G) ≤ J from le_sup_right)
  have hd28 : 28 ∣ Nat.card J := (by decide : Nat.Coprime 7 4).mul_dvd_of_dvd_of_dvd hd7 hd4
  have hd84 : 84 ∣ Nat.card J := (by decide : Nat.Coprime 28 3).mul_dvd_of_dvd_of_dvd hd28 hd3
  have he : J = H := eq_of_le_of_card_ge hJ (hH ▸ Nat.le_of_dvd Nat.card_pos hd84)
  have hFM : H.map F ≤ MarkNormalizer v := by
    change H.map F ≤ normalizer (zpowers v : Set Ambient)
    rw [← hPF]; exact le_normalizer_map F
  let b : MarkNormalizer v := ⟨F a, hFM ⟨a, a.property, rfl⟩⟩
  let B := (V.map F).subgroupOf (ambientSylow v 2)
  have hb : Nat.card B = 4 := (Nat.card_congr (subgroupOfEquivOfLe hV).toEquiv).trans
    ((Subgroup.card_map_of_injective hF).trans hU)
  refine ⟨F, ⟨⟨B,hb⟩,b⟩, hF, ?_⟩
  change H.map F = (zpowers v ⊔ B.map _) ⊔ zpowers _
  rw [← he]; change ((P.toSubgroup ⊔ V) ⊔ zpowers (a : G)).map F = _
  rw [Subgroup.map_sup, Subgroup.map_sup, hPF, MonoidHom.map_zpowers,
    show B.map (ambientSylow v 2).subtype = V.map F from map_subgroupOf_eq_of_le hV]

private theorem mark_cover (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 13608)
    (hns : ¬ Group.IsSolvable G) (v : Ambient) (hv : v.cycleType = Multiset.replicate 4 7) :
    ∃ (c : Mark v) (t : Order4032.Involution), Nonempty (G ≃* ↥(model v c ⊔ zpowers t.val)) := by
  let P : Sylow 7 G := default
  let H := normalizer (P : Set G)
  obtain ⟨_, _, hH⟩ := Order13608.seven_structure hG hns P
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

end Erdos1160.Order13608

namespace Erdos1160

open Order13608 Order4536 in
theorem gWith_order13608_simple_le :
    gWith (fun G => IsSimpleGroup G) 13608 ≤ 1541080238620485084512256 := by
  classical
  obtain ⟨v, hv⟩ := (Perm.exists_with_cycleType_iff (Fin 28) (m := Multiset.replicate 4 7)).mpr
    (by decide +kernel)
  let T := Mark v × Order4032.Involution
  let f (x : T) := cls (FiniteGrp.of ↥(model v x.1 ⊔ zpowers x.2.val))
  have hcov : classesWith (fun G => IsSimpleGroup G) 13608 ⊆ Set.range f := by
    rintro _ ⟨G, ⟨hG, hs⟩, rfl⟩
    let : IsSimpleGroup G := hs
    let : IsSimpleGroup G := hs
    have hns := SeedFourteen.nonsolvable_of_simple_composite_even G (hG ▸ (by decide)) (hG ▸ (by decide))
    obtain ⟨c, t, he⟩ := mark_cover G hG hns v hv
    exact ⟨⟨c, t⟩, ((cls_eq_iff G _).mpr he).symm⟩
  have hm : Nat.card (MarkNormalizer v) ≤ 345744 := Nat.le_of_dvd (by decide) (normalizer_card_dvd v hv)
  have h16 := (ambientSylow_bounds v hv).1
  have hcard := card_subgroups_of_order_le_sylow_bounds_shortened (ambientSylow v 2) 4 16
    (fun _ _ U => (Nat.le_of_dvd Nat.card_pos U.toSubgroup.card_subgroup_dvd_card).trans h16)
  have hb : Nat.card (FourMark v) ≤ 256 := hcard.trans (by
    rw [show (4 : ℕ).primeFactors.card = 1 by decide +kernel,
      show (4 : ℕ).primeFactorsList.length = 2 by decide +kernel, pow_one]
    change Nat.card (ambientSylow v 2) * 16 ≤ 256
    omega)
  have ht : Nat.card T ≤ 1541080238620485084512256 := by
    rw [Nat.card_prod, show Nat.card (Mark v) = _ from Nat.card_prod _ _]
    exact Nat.mul_le_mul (Nat.mul_le_mul hb hm) Order4032.card_involution_le
  exact (Set.ncard_le_ncard hcov (Set.finite_range _)).trans
    ((Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective).trans ht)

end Erdos1160
