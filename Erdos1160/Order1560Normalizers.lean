module

public import Erdos1160.Order1560RadicalFree

import Erdos1160.Order1560OrbitBound
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Transfer

/-!
# Sylow normalizers in a simple group of order 1560

The order-three subgroups of a point stabilizer are self-normalizing
there. Each has at most four fixed points. A unique fixed point would
make it self-normalizing in the whole group, contrary to transfer.
-/

@[expose] public section

open MulAction Subgroup

namespace Erdos1160

variable {G : Type} [Group G] [Finite G]
variable [Fact (Nat.Prime 3)] [Fact (Nat.Prime 13)]

omit [Fact (Nat.Prime 3)] in
private theorem centralizer_sylow_thirteen_eq_of_order_normalizer
    (P : Sylow 13 G) (hP : Nat.card P = 13)
    (hH : Nat.card (normalizer (P : Set G)) = 39)
    (hNC : ¬ normalizer (P : Set G) ≤ centralizer (P : Set G)) :
    centralizer (P : Set G) = (P : Subgroup G) := by
  let C := centralizer (P : Set G)
  let H := normalizer (P : Set G)
  let : IsCyclic P := isCyclic_of_prime_card hP
  have hPC : (P : Subgroup G) ≤ C := Subgroup.le_centralizer (H := (P : Subgroup G))
  have hCH : C ≤ H := centralizer_le_normalizer _
  have hCD : Nat.card C ∣ 39 := hH ▸ Subgroup.card_dvd_of_le hCH
  have hP13 : 13 ∣ Nat.card C := hP ▸ Subgroup.card_dvd_of_le hPC
  have hcert : ∀ d : Fin 40, d.val ∣ 39 → 13 ∣ d.val → d.val = 13 ∨ d.val = 39 := by
    decide +kernel
  have hc : Nat.card C = 13 ∨ Nat.card C = 39 :=
    hcert ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hCD)⟩ hCD hP13
  rcases hc with h13 | h39
  · exact (Subgroup.eq_of_le_of_card_ge hPC (h13.trans hP.symm).le).symm
  · have he : C = H := Subgroup.eq_of_le_of_card_ge hCH (hH.trans h39.symm).le
    exact (hNC he.symm.le).elim

/-- The stabilizer of a Sylow thirteen subgroup has thirteen Sylow three
subgroups. -/
theorem order1560_card_sylow_three_in_thirteen_normalizer
    (P : Sylow 13 G) (hP : Nat.card P = 13)
    (hH : Nat.card (normalizer (P : Set G)) = 39)
    (hNC : ¬ normalizer (P : Set G) ≤ centralizer (P : Set G)) :
    Nat.card (Sylow 3 (normalizer (P : Set G))) = 13 := by
  classical
  let H := normalizer (P : Set G)
  change Nat.card (Sylow 3 H) = 13
  let R : Sylow 3 H := default
  obtain ⟨hR, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul R (a := 1) (k := 13) hH (by decide)
  have hD : Nat.card (Sylow 3 H) ∣ 13 := hi ▸ R.card_dvd_index
  rcases (Nat.dvd_prime (Fact.out : Nat.Prime 13)).mp hD with h1 | h13
  · let : Subsingleton (Sylow 3 H) := Finite.card_le_one_iff_subsingleton.mp h1.le
    let : (R : Subgroup H).Normal := R.normal_of_subsingleton
    let A := (P : Subgroup G).subgroupOf H
    let : A.Normal := Subgroup.normal_in_normalizer
    have hA : Nat.card A = 13 :=
      (Nat.card_congr (Subgroup.subgroupOfEquivOfLe P.le_normalizer).toEquiv).trans hP
    have hd : Disjoint (R : Subgroup H) A :=
      Subgroup.disjoint_of_coprime_natCard (by rw [hR, hA]; decide)
    have hcomm : ⁅(R : Subgroup H), A⁆ ≤ (R : Subgroup H) ⊓ A :=
      le_inf (Subgroup.commutator_le_left _ _) (Subgroup.commutator_le_right _ _)
    have hcent : (R : Subgroup H) ≤ centralizer (A : Set H) :=
      Subgroup.commutator_eq_bot_iff_le_centralizer.mp
        (le_bot_iff.mp (disjoint_iff.mp hd ▸ hcomm))
    have hmap : (R : Subgroup H).map H.subtype ≤ centralizer (P : Set G) := by
      rintro _ ⟨r, hr, rfl⟩
      apply Subgroup.mem_centralizer_iff.mpr
      intro a ha
      let a' : H := ⟨a, P.le_normalizer ha⟩
      exact congrArg Subtype.val ((Subgroup.mem_centralizer_iff.mp (hcent hr)) a' ha)
    have hcard : Nat.card ((R : Subgroup H).map H.subtype) = 3 :=
      (Subgroup.card_map_of_injective H.subtype_injective).trans hR
    have hbad : 3 ∣ 13 := by
      have hh := Subgroup.card_dvd_of_le hmap
      rwa [hcard, centralizer_sylow_thirteen_eq_of_order_normalizer P hP hH hNC, hP] at hh
    exact ((by decide : ¬ (3 : ℕ) ∣ 13) hbad).elim
  · exact h13

omit [Fact (Nat.Prime 3)] [Fact (Nat.Prime 13)] in
private theorem normalizer_of_sylow_three_le_of_unique_fixed_point
    (P : Sylow 13 G) (L : Subgroup G) (hL : L ≤ normalizer (P : Set G))
    (h1 : Nat.card (fixedPoints L (Sylow 13 G)) = 1) :
    normalizer (L : Set G) ≤ normalizer (P : Set G) := by
  let Ω := Sylow 13 G
  let F := fixedPoints L Ω
  let : Subsingleton F := Finite.card_le_one_iff_subsingleton.mp h1.le
  have hP : P ∈ F := mem_fixedPoints.mpr fun a =>
    Sylow.smul_eq_iff_mem_normalizer.mpr (hL a.property)
  intro g hg
  have hgP : g • P ∈ F := by
    apply mem_fixedPoints.mpr
    intro a
    have ha : g⁻¹ * (a : G) * g ∈ L := by
      have hi : g⁻¹ ∈ normalizer (L : Set G) := (normalizer (L : Set G)).inv_mem hg
      simpa only [inv_inv] using ((Subgroup.mem_normalizer_iff.mp hi) (a : G)).mp a.property
    let b : L := ⟨g⁻¹ * (a : G) * g, ha⟩
    change (a : G) • (g • P) = g • P
    have he : (a : G) * g = g * (b : G) := by
      change (a : G) * g = g * (g⁻¹ * (a : G) * g)
      simp only [← mul_assoc, mul_inv_cancel, one_mul]
    rw [← mul_smul, he, mul_smul]
    exact congrArg (g • ·) (mem_fixedPoints.mp hP b)
  exact Sylow.smul_eq_iff_mem_normalizer.mp
    (congrArg Subtype.val (Subsingleton.elim (⟨g • P, hgP⟩ : F) ⟨P, hP⟩))

omit [Fact (Nat.Prime 13)] in
private theorem false_of_simple_order1560_self_normalizing_sylow_three
    [IsSimpleGroup G] (hG : Nat.card G = 1560) (L : Sylow 3 G)
    (hN : normalizer (L : Set G) = (L : Subgroup G)) : False := by
  have hL := sylow_card_index_of_card_eq_prime_pow_mul L (a := 1) (k := 520) hG (by decide)
  let : IsCyclic L := isCyclic_of_prime_card hL.1
  have hC : normalizer (L : Set G) ≤ centralizer (L : Set G) :=
    hN.symm ▸ Subgroup.le_centralizer (H := (L : Subgroup G))
  let K := (MonoidHom.transferSylow L hC).ker
  have hK : Nat.card K = 520 :=
    (MonoidHom.ker_transferSylow_isComplement' L hC).index_eq_card.symm.trans hL.2
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal K with hb | ht
  · rw [hb, Subgroup.card_bot] at hK
    contradiction
  · rw [ht, Subgroup.card_top, hG] at hK
    contradiction

/-- In a simple group of order 1560, a Sylow three subgroup in a Sylow
thirteen normalizer fixes exactly four Sylow thirteen subgroups. -/
theorem order1560_exists_sylow_three_fixing_four [IsSimpleGroup G]
    (hG : Nat.card G = 1560) (h40 : Nat.card (Sylow 13 G) = 40)
    (P : Sylow 13 G) (hH : Nat.card (normalizer (P : Set G)) = 39)
    (hNC : ¬ normalizer (P : Set G) ≤ centralizer (P : Set G)) :
    ∃ L : Sylow 3 G, Nat.card (fixedPoints L (Sylow 13 G)) = 4 := by
  classical
  let H := normalizer (P : Set G)
  let R : Sylow 3 H := default
  have hP : Nat.card P = 13 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 120) hG (by decide)).1
  have hR := sylow_card_index_of_card_eq_prime_pow_mul R (a := 1) (k := 13) hH (by decide)
  have hRc : Nat.card (Sylow 3 H) = 13 :=
    order1560_card_sylow_three_in_thirteen_normalizer P hP hH hNC
  let T := (R : Subgroup H).map H.subtype
  have hT : Nat.card T = 3 :=
    (Subgroup.card_map_of_injective H.subtype_injective).trans hR.1
  let L : Sylow 3 G := Sylow.ofCard T (by rw [hT, hG]; decide +kernel)
  have hLH : (L : Subgroup G) ≤ H :=
    ((R : Subgroup H).map_le_range H.subtype).trans_eq H.range_subtype
  have hLC : ¬ (L : Subgroup G) ≤ centralizer (P : Set G) := by
    intro h
    have hd := Subgroup.card_dvd_of_le h
    change Nat.card T ∣ Nat.card (centralizer (P : Set G)) at hd
    rw [hT, centralizer_sylow_thirteen_eq_of_order_normalizer P hP hH hNC, hP] at hd
    exact (by decide : ¬ (3 : ℕ) ∣ 13) hd
  have hle := order1560_sylow_three_fixedPoints_le_four P hP h40 (L : Subgroup G) hLH hLC
  have hm := L.isPGroup'.card_modEq_card_fixedPoints (Sylow 13 G)
  rw [h40] at hm
  change 40 % 3 = Nat.card (fixedPoints L (Sylow 13 G)) % 3 at hm
  have hc : Nat.card (fixedPoints L (Sylow 13 G)) = 1 ∨
      Nat.card (fixedPoints L (Sylow 13 G)) = 4 := by omega
  refine ⟨L, hc.resolve_left fun h1 => ?_⟩
  have hNH := normalizer_of_sylow_three_le_of_unique_fixed_point P (L : Subgroup G) hLH h1
  have hRnorm : normalizer (R : Set H) = (R : Subgroup H) := by
    let B := normalizer (R : Set H)
    have hcard : Nat.card B * Nat.card (Sylow 3 H) = Nat.card H :=
      R.card_eq_index_normalizer.symm ▸ B.card_mul_index
    have hB : Nat.card B = 3 := by
      rw [hRc, show Nat.card H = 39 from hH] at hcard
      omega
    exact (Subgroup.eq_of_le_of_card_ge R.le_normalizer (hB.trans hR.1.symm).le).symm
  have hLsub : (L : Subgroup G).subgroupOf H = (R : Subgroup H) := by
    change T.comap H.subtype = (R : Subgroup H)
    exact Subgroup.comap_map_eq_self_of_injective H.subtype_injective (R : Subgroup H)
  have hNsub : (normalizer (L : Set G)).subgroupOf H = (R : Subgroup H) := calc
    _ = normalizer ((L : Subgroup G).subgroupOf H) := Subgroup.subgroupOf_normalizer_eq hLH
    _ = normalizer (R : Set H) := congrArg (fun K : Subgroup H => normalizer (K : Set H)) hLsub
    _ = _ := hRnorm
  have hNL : normalizer (L : Set G) = (L : Subgroup G) := by
    calc
      _ = ((normalizer (L : Set G)).subgroupOf H).map H.subtype :=
        (Subgroup.map_subgroupOf_eq_of_le hNH).symm
      _ = (R : Subgroup H).map H.subtype := by rw [hNsub]
      _ = _ := rfl
  exact false_of_simple_order1560_self_normalizing_sylow_three hG L hNL

end Erdos1160

/-- info: 'Erdos1160.order1560_exists_sylow_three_fixing_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1560_exists_sylow_three_fixing_four
