module

public import Erdos1160.Order4032LocalDegree
import all Erdos1160.Order1440SharedThreeNormalizer
import Erdos1160.FourSylowThree

/-! # A shared line with normalizer of order thirty-six -/

@[expose] public section

namespace Erdos1160

variable {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]

private theorem order4032_degree_of_characteristic_three (hG : Nat.card G = 4032) {D : Subgroup G}
    (hN : Nat.card (Subgroup.normalizer (D : Set G)) = 36)
    (hchar : (D.subgroupOf (Subgroup.normalizer (D : Set G))).Characteristic)
    (T : Subgroup (Subgroup.normalizer (D : Set G))) [T.Normal] (hT : Nat.card T = 4) :
    Order4032SmallIndex G := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let N := Subgroup.normalizer (D : Set G)
  let K := T.map N.subtype
  let M := Subgroup.normalizer (K : Set G)
  have hKN : K ≤ N := Subgroup.map_subtype_le T
  have hK : Nat.card K = 4 := (Subgroup.card_map_of_injective N.subtype_injective).trans hT
  have hNM : N ≤ M := by
    apply (Subgroup.normal_subgroupOf_iff_le_normalizer hKN).mp
    change ((T.map N.subtype).comap N.subtype).Normal
    rw [Subgroup.comap_map_eq_self_of_injective N.subtype_injective]
    infer_instance
  have h36M : 36 ∣ Nat.card M := hN ▸ Subgroup.card_dvd_of_le hNM
  have h8M : 8 ∣ Nat.card M := Sylow.prime_pow_dvd_card_normalizer (p := 2) (n := 2)
    (by rw [hG]; decide) hK
  have hMproper := order4032_normalizer_proper K (by rw [hK]; decide) (by rw [hK, hG]; decide)
  by_cases hbig : 144 ≤ Nat.card M
  · exact order4032_small_index_of_card hG M hMproper hbig
  have hMpos : 0 < Nat.card M := Nat.card_pos
  have h72 : Nat.card M = 72 := by
    obtain ⟨k, hk⟩ := Nat.lcm_dvd h36M h8M
    change Nat.card M = 72 * k at hk
    omega
  have hMNnormal : (N.subgroupOf M).Normal := by
    apply Subgroup.normal_of_index_eq_two
    have he := (N.subgroupOf M).card_mul_index
    rw [(Nat.card_congr (Subgroup.subgroupOfEquivOfLe hNM).toEquiv).trans hN, h72] at he
    omega
  have hMN : M ≤ Subgroup.normalizer (N : Set G) :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hNM).mp hMNnormal
  have hMD : M ≤ N := by
    apply Subgroup.le_normalizer_iff.mpr
    intro x hx d hd
    let e := N.normalizerMonoidHom ⟨x, hMN hx⟩
    have he := Subgroup.characteristic_iff_le_comap.mp hchar e
      (show (⟨d, D.le_normalizer hd⟩ : N) ∈ D.subgroupOf N from hd)
    exact he
  exfalso
  have hh := Subgroup.card_le_of_le hMD
  change Nat.card M ≤ Nat.card N at hh
  rw [hN] at hh
  obtain ⟨d, hd⟩ := Nat.lcm_dvd h36M h8M
  change Nat.card M = 72 * d at hd
  omega

/-- The line is characteristic in its order-36 normalizer; its normal four
therefore has an ambient normalizer of order at least 144. -/
theorem order4032_small_index_of_shared_line_thirty_six [Fact (Nat.Prime 3)]
    (hG : Nat.card G = 4032) {P R : Sylow 3 G} (hPR : P ≠ R)
    (D : Subgroup G) (hD : Nat.card D = 3)
    (hDP : D ≤ (P : Subgroup G)) (hDR : D ≤ (R : Subgroup G))
    (hN : Nat.card (Subgroup.normalizer (D : Set G)) = 36) : Order4032SmallIndex G := by
  classical
  let N := Subgroup.normalizer (D : Set G)
  have hP (S : Sylow 3 G) : Nat.card S = 9 :=
    (sylow_card_index_of_card_eq_prime_pow_mul S (a := 2) (k := 448) hG (by decide)).1
  let : IsMulCommutative P := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) (hP P)
  let : IsMulCommutative R := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) (hP R)
  have hPN : (P : Subgroup G) ≤ N :=
    (Subgroup.le_centralizer_iff.mp (hDP.trans P.le_centralizer)).trans
      (Subgroup.centralizer_le_normalizer _)
  have hRN : (R : Subgroup G) ≤ N :=
    (Subgroup.le_centralizer_iff.mp (hDR.trans R.le_centralizer)).trans
      (Subgroup.centralizer_le_normalizer _)
  let P' := P.subtype hPN
  let R' := R.subtype hRN
  have hP' : Nat.card P' = 9 :=
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hPN).toEquiv).trans (hP P)
  have hR' : Nat.card R' = 9 :=
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hRN).toEquiv).trans (hP R)
  have hPR' : P' ≠ R' := fun h => hPR (Sylow.subtype_injective h)
  have hspos : 1 < Nat.card (Sylow 3 N) :=
    Finite.one_lt_card_iff_nontrivial.mpr ⟨⟨P', R', hPR'⟩⟩
  have hs := card_sylow_modEq_one 3 N
  change Nat.card (Sylow 3 N) % 3 = 1 at hs
  have h4 : 4 ≤ Nat.card (Sylow 3 N) := by omega
  have hd := P'.card_dvd_index
  have hidx : 4 ≤ P'.index :=
    h4.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero (P' : Subgroup N).index_ne_zero_of_finite) hd)
  have hprod := P'.card_mul_index
  rw [hP'] at hprod
  have hcount : Nat.card (Sylow 3 N) = 4 := by
    have hle := Nat.le_of_dvd (by omega : 0 < P'.index) hd
    change Nat.card N = 36 at hN
    omega
  obtain ⟨T, hTnormal, hT⟩ := exists_normal_four_of_four_sylow_three hN P' hcount
  let : T.Normal := hTnormal
  let D' := D.subgroupOf N
  have hD' : Nat.card D' = 3 :=
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe D.le_normalizer).toEquiv).trans hD
  have hD'p : IsPGroup 3 D' := IsPGroup.of_card (n := 1) hD'
  let I := (P' : Subgroup N) ⊓ (R' : Subgroup N)
  have hIlt : I < (P' : Subgroup N) := lt_of_le_of_ne inf_le_left (fun he => by
    apply hPR'
    apply Sylow.ext
    have hle : (P' : Subgroup N) ≤ (R' : Subgroup N) := by
      rw [← he]
      exact inf_le_right
    exact Subgroup.eq_of_le_of_card_ge hle (hR'.trans hP'.symm).le)
  have hIcard : Nat.card I ≤ 3 := by
    have hlt := (Subgroup.card_lt_of_lt hIlt).trans_eq hP'
    have hdiv : Nat.card I ∣ 9 :=
      hP' ▸ Subgroup.card_dvd_of_le (show I ≤ (P' : Subgroup N) from inf_le_left)
    have hsmall : ∀ n : Fin 9, n.val ∣ 9 → n.val ≤ 3 := by decide +kernel
    exact hsmall ⟨Nat.card I, hlt⟩ hdiv
  have hDI : D' = I := Subgroup.eq_of_le_of_card_ge
    (le_inf (hD'p.le_sylow_of_normal P') (hD'p.le_sylow_of_normal R')) (by rw [hD']; exact hIcard)
  have hchar : D'.Characteristic := characteristic_of_contains_normal_p_subgroups D' hD'p
    (fun L hL hg => by
      let : L.Normal := hL
      rw [hDI]
      exact le_inf (hg.le_sylow_of_normal P') (hg.le_sylow_of_normal R'))
  exact order4032_degree_of_characteristic_three hG hN hchar T hT

end Erdos1160
