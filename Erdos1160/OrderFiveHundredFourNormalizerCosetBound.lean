module

public import Erdos1160.OrderFiveHundredFour

import all Erdos1160.OrderFiveHundredFourDegreeNine
import Erdos1160.OrderFiveHundredFourNonSimple
import Erdos1160.OrderFiveHundredFourSimpleSylow
import Erdos1160.OrderFiveHundredFourSimpleTwo
import Erdos1160.HigmanThirdLayerRankOneUnion

/-!
# Quotienting the choice of the order-504 normalizer generator
-/

@[expose] public section

open CategoryTheory Equiv Finset

namespace Erdos1160

/-- The normalizer generator can be chosen modulo the fixed Sylow seven
subgroup. The resulting twelve choices suffice for the degree-nine count. -/
theorem order_five_hundred_four_degree_nine_classes_le_311040 :
    gWith HasThirtySixSylowSevenDegreeNine 504 ≤ 311040 := by
  classical
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let S : Sylow 7 Ambient := Classical.choice inferInstance
  have hS : Nat.card S = 7 :=
    (sylow_card_index_of_card_eq_prime_pow_mul S (a := 1) (k := 51840) card_ambient (by decide)).1
  let H := Subgroup.normalizer ((S : Subgroup Ambient) : Set Ambient)
  let L := (S : Subgroup Ambient).subgroupOf H
  let code (t : ChartChoice S) : H ⧸ L := t.val
  let I := Set.range code
  let choose (i : I) := i.property.choose
  have hchoose (i : I) : code (choose i) = i.val := i.property.choose_spec
  let J (i : I) := chartNormalizer S (choose i).val.val
  let A (i : I) := Ambient ⧸ J i
  let rep {i : I} (q : A i) : Ambient := Classical.choose (QuotientGroup.mk_surjective q)
  have hrep {i : I} (q : A i) : (rep q : A i) = q := Classical.choose_spec (QuotientGroup.mk_surjective q)
  let model (c : Σ i : I, A i) :=
    cls (FiniteGrp.of (Subgroup.closure ((J c.1 : Set Ambient) ∪ {rep c.2})))
  have hcover : classesWith HasThirtySixSylowSevenDegreeNine 504 ⊆ Set.range model := by
    rintro _ ⟨G, ⟨hG, hg⟩, rfl⟩
    obtain ⟨t, u, ⟨e⟩⟩ := normalizer_chart_of_degree_nine S G hG hg
    let i : I := ⟨code t, t, rfl⟩
    have hcoset : code (choose i) = code t := hchoose i
    have hmem : (choose i).val⁻¹ * t.val ∈ L := QuotientGroup.eq.mp hcoset
    have hmemS : (choose i).val.val⁻¹ * t.val.val ∈ (S : Subgroup Ambient) := hmem
    have hJ : J i = chartNormalizer S t.val.val :=
      closure_eq_of_same_coset S (QuotientGroup.eq.mpr hmemS)
    let q : A i := u
    have hmodels := closure_eq_of_same_coset (J i) (hrep q)
    have hset : Subgroup.closure ((chartNormalizer S t.val.val : Set Ambient) ∪ {u}) =
        Subgroup.closure ((J i : Set Ambient) ∪ {rep q}) := by rw [← hJ, hmodels]
    exact ⟨⟨i, q⟩, ((cls_eq_iff G _).mpr ⟨e.trans (MulEquiv.subgroupCongr hset)⟩).symm⟩
  have hH : Nat.card H ≤ 84 := card_normalizer_seven_perm_nine_le S hS
  have hL : Nat.card L = 7 := by
    have h := Nat.card_congr
      (Subgroup.subgroupOfEquivOfLe (Subgroup.le_normalizer (H := (S : Subgroup Ambient)))).toEquiv
    exact h.trans hS
  have hindex : Nat.card (H ⧸ L) ≤ 12 := by
    have hp := L.card_mul_index
    rw [hL, L.index_eq_card] at hp
    omega
  have hI : Nat.card I ≤ 12 :=
    (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans hindex
  have hA (i : I) : Nat.card (A i) = 25920 := by
    have hp := (J i).card_mul_index
    have hJ : Nat.card (J i) = 14 := (choose i).property
    rw [hJ, card_ambient, Subgroup.index_eq_card] at hp
    change 14 * Nat.card (A i) = 362880 at hp
    omega
  let : Fintype I := Fintype.ofFinite I
  calc
    _ ≤ (Set.range model).ncard := Set.ncard_le_ncard hcover (Set.finite_range model)
    _ ≤ Nat.card (Σ i : I, A i) := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ = ∑ i : I, Nat.card (A i) := Nat.card_sigma
    _ = 25920 * Nat.card I := by
      simp only [hA, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [Nat.card_eq_fintype_card, Nat.mul_comm]
      rfl
    _ ≤ 311040 := Nat.mul_le_mul_left _ hI

/-- The sharper degree-nine count gives at most 873880 classes at order 504. -/
theorem g_five_hundred_four_le_873880 : g 504 ≤ 873880 := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have hcov : classesWith (fun G : FiniteGrp.{0} => IsSimpleGroup G) 504 ⊆
      classesWith HasThirtySixSylowSevenDegreeNine 504 := by
    rintro _ ⟨G, ⟨hG, hS⟩, rfl⟩
    let : IsSimpleGroup G := hS
    have h := has_thirty_six_sylow_seven_degree_nine_of_simple G
      (order_five_hundred_four_simple_card_sylow_two hG)
      (order_five_hundred_four_simple_card_sylow_seven hG)
    exact ⟨G, ⟨hG, h⟩, rfl⟩
  have hs := (Set.ncard_le_ncard hcov (classesWith_finite _ _)).trans
    order_five_hundred_four_degree_nine_classes_le_311040
  let Q (b : Bool) (G : FiniteGrp.{0}) :=
    if b then IsSimpleGroup G else ¬ IsSimpleGroup G
  have h := Higman.gWith_le_sum_of_order_cover Q (P := fun _ => True) (n := 504) (by
    intro G _ _
    by_cases hS : IsSimpleGroup G
    · exact ⟨true, hS⟩
    · exact ⟨false, hS⟩)
  have hg : gWith (fun _ => True) 504 = g 504 := by simp [gWith, g]
  rw [hg] at h
  simp only [Fintype.sum_bool, Q, Bool.false_eq_true, ite_false, ite_true] at h
  exact h.trans (Nat.add_le_add hs gWith_nonsimple_order_five_hundred_four_le)

end Erdos1160

/--
info: 'Erdos1160.g_five_hundred_four_le_873880' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_five_hundred_four_le_873880
