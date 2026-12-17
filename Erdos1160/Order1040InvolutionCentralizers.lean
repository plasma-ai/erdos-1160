module

public import Erdos1160.Order1040SylowFixedPoints

import all Erdos1160.Order1716ElementCounts

/-!
# Centralizer orders and centralized Sylow five subgroups at order 1040
-/

@[expose] public section

open MulAction

namespace Erdos1160

variable {G : Type*} [Group G]

private theorem sylow_le_involution_centralizer_iff {p : ℕ} (P : Sylow p G)
    (t : G) : (P : Subgroup G) ≤ Subgroup.centralizer ({t} : Set G) ↔
      t ∈ Subgroup.centralizer (P : Set G) := by
  constructor
  · intro h a ha
    exact Subgroup.mem_centralizer_singleton_iff.mp (h ha)
  · intro h a ha
    exact Subgroup.mem_centralizer_singleton_iff.mpr (h a ha)

variable [Finite G] [IsSimpleGroup G]

private theorem order1040_simple_involution_centralizer_card_dvd_eighty (hG : Nat.card G = 1040)
    {t : G} (ht : orderOf t = 2) : Nat.card (Subgroup.centralizer ({t} : Set G)) ∣ 80 := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  let C := Subgroup.centralizer ({t} : Set G)
  have hn : ¬ 13 ∣ Nat.card C := prime_not_dvd_involution_centralizer (by decide)
    (fun P => (sylowThirteen_card_index_of_order1040 hG P).1)
    (fun P => by rw [order1040_simple_centralizer_sylow_thirteen hG P,
      (sylowThirteen_card_index_of_order1040 hG P).1]) ht
  have hd : Nat.card C ∣ 13 * 80 := by
    change Nat.card C ∣ 1040
    rw [← hG]
    exact C.card_subgroup_dvd_card
  exact ((Fact.out : Nat.Prime 13).coprime_iff_not_dvd.mpr hn).symm.dvd_of_dvd_mul_left hd

private theorem order1040_sylow_five_of_centralizer_card [Fact (Nat.Prime 5)]
    (hG : Nat.card G = 1040) {t : G} (ht : orderOf t = 2)
    (hfive : 5 ∣ Nat.card (Subgroup.centralizer ({t} : Set G))) :
    Nat.card (Sylow 5 (Subgroup.centralizer ({t} : Set G))) = 1 := by
  let C := Subgroup.centralizer ({t} : Set G)
  have hpos := Nat.prime_five.factorization_pos_of_dvd (Nat.card_pos (α := C)).ne' hfive
  have hle := (Nat.factorization_le_iff_dvd (Nat.card_pos (α := C)).ne'
    (by decide : (1040 : ℕ) ≠ 0)).mpr (hG ▸ C.card_subgroup_dvd_card) 5
  have hfac : (Nat.card C).factorization 5 = 1 := by
    have hv : (1040 : ℕ).factorization 5 = 1 := by decide +kernel
    omega
  have hP (P : Sylow 5 C) : Nat.card P = 5 := by rw [P.card_eq_multiplicity, hfac]; decide
  have hmul (P : Sylow 5 C) : Nat.card ((P : Subgroup C).map C.subtype) = 5 :=
    (Subgroup.card_map_of_injective C.subtype_injective).trans (hP P)
  let image (P : Sylow 5 C) : Sylow 5 G := Sylow.ofCard ((P : Subgroup C).map C.subtype) (by
    rw [hmul P, hG]
    decide +kernel)
  have himage (P : Sylow 5 C) : t ∈ Subgroup.centralizer (image P : Set G) := by
    apply (sylow_le_involution_centralizer_iff (image P) t).mp
    rintro _ ⟨a, _, rfl⟩
    exact a.property
  let code (P : Sylow 5 C) : fixedBy (Sylow 5 G) t :=
    ⟨image P, mem_fixedBy.mpr (Sylow.smul_eq_iff_mem_normalizer.mpr
      (Subgroup.centralizer_le_normalizer _ (himage P)))⟩
  have hinj : Function.Injective code := by
    intro P Q h
    apply Sylow.ext
    apply Subgroup.map_injective C.subtype_injective
    exact congrArg (fun X : fixedBy (Sylow 5 G) t => (X.val : Subgroup G)) h
  have hcount := Nat.card_le_card_of_injective code hinj
  let P : Sylow 5 C := default
  rw [order1040_simple_card_fixedBy_sylow_five_of_centralizes hG ht (image P) (himage P)] at hcount
  have hmod := card_sylow_modEq_one 5 C
  change Nat.card (Sylow 5 C) % 5 = 1 % 5 at hmod
  have hidx : P.index ∣ 16 := by
    have hd := order1040_simple_involution_centralizer_card_dvd_eighty hG ht
    change Nat.card C ∣ 5 * 16 at hd
    rw [← P.card_mul_index, hP P] at hd
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 5)).mp hd
  have hd := P.card_dvd_index.trans hidx
  have hcase : Nat.card (Sylow 5 C) = 1 ∨ Nat.card (Sylow 5 C) = 6 := by omega
  exact hcase.resolve_right (fun h => (by decide : ¬ 6 ∣ 16) (h ▸ hd))

/-- An involution centralizing a Sylow five subgroup centralizes exactly one.
Its centralizer lies in the normalizer of that subgroup. -/
theorem order1040_simple_involution_centralizes_unique_sylow_five [Fact (Nat.Prime 5)]
    (hG : Nat.card G = 1040) {t : G} (ht : orderOf t = 2) (P : Sylow 5 G)
    (htP : t ∈ Subgroup.centralizer (P : Set G)) :
    Nat.card {Q : Sylow 5 G // t ∈ Subgroup.centralizer (Q : Set G)} = 1 ∧
      Subgroup.centralizer ({t} : Set G) ≤ Subgroup.normalizer (P : Set G) := by
  let C := Subgroup.centralizer ({t} : Set G)
  have hle := (sylow_le_involution_centralizer_iff P t).mpr htP
  have hd : 5 ∣ Nat.card C :=
    (sylowFive_card_index_of_order1040 hG P).1 ▸ Subgroup.card_dvd_of_le hle
  have hc := order1040_sylow_five_of_centralizer_card hG ht hd
  let : Subsingleton (Sylow 5 C) := Finite.card_le_one_iff_subsingleton.mp hc.le
  constructor
  · apply Nat.card_eq_one_iff_exists.mpr
    refine ⟨⟨P, htP⟩, fun Q => Subtype.ext ?_⟩
    have hQ := (sylow_le_involution_centralizer_iff Q.val t).mpr Q.property
    exact Sylow.subtype_injective (Subsingleton.elim (Q.val.subtype hQ) (P.subtype hle))
  · let V := P.subtype hle
    let : (V : Subgroup C).Normal := V.normal_of_subsingleton
    have hmap : (V : Subgroup C).map C.subtype = (P : Subgroup G) := by
      rw [show (V : Subgroup C) = (P : Subgroup G).subgroupOf C from Sylow.coe_subtype P hle,
        Subgroup.map_subgroupOf_eq_of_le hle]
    intro a ha
    have hm : a ∈ (Subgroup.normalizer (V : Set C)).map C.subtype := by
      refine ⟨⟨a, ha⟩, ?_, rfl⟩
      change (⟨a, ha⟩ : C) ∈ Subgroup.normalizer ((V : Subgroup C) : Set C)
      rw [(V : Subgroup C).normalizer_eq_top]
      exact Subgroup.mem_top _
    have he := Subgroup.le_normalizer_map (H := (V : Subgroup C)) C.subtype hm
    rwa [hmap] at he

/-- The centralizer of an involution has order dividing 16 when it has no factor
five. Otherwise it divides 40, and the involution normalizes six Sylow five
subgroups and centralizes exactly one of them. -/
theorem order1040_simple_involution_centralizer_cases [Fact (Nat.Prime 5)]
    (hG : Nat.card G = 1040) {t : G} (ht : orderOf t = 2) :
    (Nat.card (Subgroup.centralizer ({t} : Set G)) ∣ 16 ∧
      Nat.card {P : Sylow 5 G // t ∈ Subgroup.centralizer (P : Set G)} = 0) ∨
    (5 ∣ Nat.card (Subgroup.centralizer ({t} : Set G)) ∧
      Nat.card (Subgroup.centralizer ({t} : Set G)) ∣ 40 ∧
      Nat.card (fixedBy (Sylow 5 G) t) = 6 ∧
      Nat.card {P : Sylow 5 G // t ∈ Subgroup.centralizer (P : Set G)} = 1) := by
  let C := Subgroup.centralizer ({t} : Set G)
  by_cases h : 5 ∣ Nat.card C
  · right
    let V : Sylow 5 C := default
    have hVdiv : 5 ∣ Nat.card V := V.dvd_card_of_dvd_card h
    have hp : IsPGroup 5 ((V : Subgroup C).map C.subtype) := V.isPGroup'.map C.subtype
    obtain ⟨P, hpP⟩ := hp.exists_le_sylow
    have he : (V : Subgroup C).map C.subtype = (P : Subgroup G) := by
      apply Subgroup.eq_of_le_of_card_ge hpP
      rw [Subgroup.card_map_of_injective C.subtype_injective, (sylowFive_card_index_of_order1040 hG P).1]
      exact Nat.le_of_dvd Nat.card_pos hVdiv
    have hPC : (P : Subgroup G) ≤ C := by
      rw [← he]
      rintro _ ⟨a, _, rfl⟩
      exact a.property
    have htP := (sylow_le_involution_centralizer_iff P t).mp hPC
    obtain ⟨hcount, hnorm⟩ := order1040_simple_involution_centralizes_unique_sylow_five hG ht P htP
    exact ⟨h, order1040_simple_card_normalizer_five hG P ▸ Subgroup.card_dvd_of_le hnorm,
      order1040_simple_card_fixedBy_sylow_five_of_centralizes hG ht P htP, hcount⟩
  · left
    have hd : Nat.card C ∣ 5 * 16 := order1040_simple_involution_centralizer_card_dvd_eighty hG ht
    refine ⟨(Nat.prime_five.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_left hd, ?_⟩
    let : IsEmpty {P : Sylow 5 G // t ∈ Subgroup.centralizer (P : Set G)} := ⟨fun P =>
      h ((sylowFive_card_index_of_order1040 hG P.val).1 ▸ Subgroup.card_dvd_of_le
        ((sylow_le_involution_centralizer_iff P.val t).mpr P.property))⟩
    exact Nat.card_of_isEmpty

end Erdos1160

/-- info: 'Erdos1160.order1040_simple_involution_centralizer_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1040_simple_involution_centralizer_cases
