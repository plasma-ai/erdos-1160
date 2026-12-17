module

public import Mathlib.GroupTheory.Sylow

import Mathlib.Algebra.Group.Pointwise.Set.Card
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.GroupAction.FixedPoints
import Mathlib.GroupTheory.GroupAction.SubMulAction
import Mathlib.GroupTheory.Subgroup.Center

/-!
# Involution incidences at order 1008

Count pairs of conjugates of an involution and Sylow two subgroups
containing them. A centralizer of order 28 forces a uniform local
conjugacy class of size four whenever there are 63 Sylow two subgroups.
-/

@[expose] public section

open MulAction
open scoped BigOperators Pointwise

namespace Erdos1160

variable {G : Type} [Group G] [Finite G]
variable [Fact (Nat.Prime 2)] [Fact (Nat.Prime 7)]

omit [Fact (Nat.Prime 2)] [Fact (Nat.Prime 7)] in
private theorem fixedPoints_zpowers_eq_fixedBy
    {M X : Type} [Group M] [MulAction M X] (a : M) :
    fixedPoints (Subgroup.zpowers a) X = fixedBy X a := by
  ext x
  constructor
  · intro h
    exact mem_fixedPoints.mp h ⟨a, Subgroup.mem_zpowers a⟩
  · intro h
    refine mem_fixedPoints.mpr fun b => ?_
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp b.property
    change (b : M) • x = x
    rw [← hk]
    exact mem_fixedBy_zpow h k

omit [Finite G] [Fact (Nat.Prime 2)] [Fact (Nat.Prime 7)] in
private theorem sylow_two_fixed_iff_mem (x : G) (hx : orderOf x = 2) (S : Sylow 2 G) :
    S ∈ fixedBy (Sylow 2 G) x ↔ x ∈ S := by
  have hp : IsPGroup 2 (Subgroup.zpowers x) := IsPGroup.of_card (n := 1) (by
    rw [Nat.card_zpowers, hx, pow_one])
  rw [← fixedPoints_zpowers_eq_fixedBy, hp.sylow_mem_fixedPoints_iff, Subgroup.zpowers_le]
  rfl

private theorem seven_dvd_sylow_two_fixedBy_card (P : Sylow 7 G) (hP : Nat.card P = 7)
    (hG : Nat.card G = 1008) {t : G} (htP : t ∈ Subgroup.centralizer (P : Set G))
    (hnum : Nat.card (Sylow 2 G) = 21 ∨ Nat.card (Sylow 2 G) = 63) :
    7 ∣ Nat.card (fixedBy (Sylow 2 G) t) := by
  let X : SubMulAction P (Sylow 2 G) :=
    ⟨fixedBy (Sylow 2 G) t, fun a {S} hS => by
      apply mem_fixedBy.mpr
      change t • ((a : G) • S) = (a : G) • S
      rw [← mul_smul, (Subgroup.mem_centralizer_iff.mp htP a a.property).symm, mul_smul,
        mem_fixedBy.mp hS]⟩
  have hnone : fixedPoints P X = ∅ := by
    ext S
    constructor
    · intro hS
      have hfix : (S : Sylow 2 G) ∈ fixedPoints P (Sylow 2 G) :=
        mem_fixedPoints.mpr fun a => congrArg Subtype.val (mem_fixedPoints.mp hS a)
      have hle : (P : Subgroup G) ≤ Subgroup.normalizer ((S : Sylow 2 G) : Set G) :=
        (P : Subgroup G).sylow_mem_fixedPoints_iff.mp hfix
      have hd : 7 ∣ Nat.card (Subgroup.normalizer ((S : Sylow 2 G) : Set G)) :=
        by simpa only [hP] using Subgroup.card_dvd_of_le hle
      have hm := (Subgroup.normalizer ((S : Sylow 2 G) : Set G)).card_mul_index
      rw [← (S : Sylow 2 G).card_eq_index_normalizer, hG] at hm
      rcases hnum with hc | hc
      · rw [hc] at hm
        have hn : Nat.card (Subgroup.normalizer ((S : Sylow 2 G) : Set G)) = 48 := by omega
        exact ((by decide : ¬ 7 ∣ 48) (hn ▸ hd)).elim
      · rw [hc] at hm
        have hn : Nat.card (Subgroup.normalizer ((S : Sylow 2 G) : Set G)) = 16 := by omega
        exact ((by decide : ¬ 7 ∣ 16) (hn ▸ hd)).elim
    · exact False.elim
  have hmod := P.isPGroup'.card_modEq_card_fixedPoints X
  rw [hnone, Nat.card_coe_set_eq, Set.ncard_empty] at hmod
  exact Nat.modEq_zero_iff_dvd.mp hmod

omit [Fact (Nat.Prime 7)] in
private theorem fixedBy_card_modEq_two {t : G} (ht : orderOf t = 2) :
    Nat.card (Sylow 2 G) ≡ Nat.card (fixedBy (Sylow 2 G) t) [MOD 2] := by
  have hp : IsPGroup 2 (Subgroup.zpowers t) := IsPGroup.of_card (n := 1) (by
    rw [Nat.card_zpowers, ht, pow_one])
  simpa only [fixedPoints_zpowers_eq_fixedBy] using
    hp.card_modEq_card_fixedPoints (Sylow 2 G)

omit [Finite G] [Fact (Nat.Prime 2)] [Fact (Nat.Prime 7)] in
private theorem conj_orderOf {t x : G} (h : IsConj t x) : orderOf t = orderOf x := by
  obtain ⟨a, ha⟩ := isConj_iff.mp h
  exact SemiconjBy.orderOf_eq a (mul_inv_eq_iff_eq_mul.mp ha)

omit [Fact (Nat.Prime 7)] in
private theorem sylow_two_incidence_count (t : G) (ht : orderOf t = 2) (S : Sylow 2 G) :
    Nat.card (Sylow 2 G) * Nat.card {x : G // IsConj t x ∧ x ∈ S} =
      Nat.card (conjugatesOf t) * Nat.card (fixedBy (Sylow 2 G) t) := by
  classical
  let C := conjugatesOf t
  let Ω := Sylow 2 G
  let row (x : C) := {U : Ω // (x : G) ∈ U}
  let col (U : Ω) := {x : G // IsConj t x ∧ x ∈ U}
  let : Fintype C := Fintype.ofFinite _
  let : Fintype Ω := Fintype.ofFinite _
  let swap : (Σ x : C, row x) ≃ Σ U : Ω, col U :=
    { toFun := fun ⟨x, U⟩ => ⟨U.val, x.val, x.property, U.property⟩
      invFun := fun ⟨U, x⟩ => ⟨⟨x.val, x.property.1⟩, U, x.property.2⟩
      left_inv := by rintro ⟨⟨x, hx⟩, ⟨U, hU⟩⟩; rfl
      right_inv := by rintro ⟨U, x, hx, hU⟩; rfl }
  have hrow (x : C) : Nat.card (row x) = Nat.card (fixedBy Ω t) := by
    have hx : orderOf x.val = 2 := (conj_orderOf x.property).symm.trans ht
    obtain ⟨g, hg⟩ := isConj_iff.mp x.property
    let e : Ω ≃ Ω := MulAction.toPerm g
    have he (U : Ω) : U ∈ fixedBy Ω t ↔ e U ∈ fixedBy Ω x.val := by
      change U ∈ fixedBy Ω t ↔ g • U ∈ fixedBy Ω x.val
      rw [← hg, ← MulAction.smul_fixedBy]
      exact Set.smul_mem_smul_set_iff.symm
    calc
      _ = Nat.card (fixedBy Ω x.val) :=
        Nat.card_congr ((Equiv.refl Ω).subtypeEquiv fun U =>
          (sylow_two_fixed_iff_mem x.val hx U).symm)
      _ = _ := (Nat.card_congr (e.subtypeEquiv he)).symm
  have hcol (U : Ω) : Nat.card (col U) = Nat.card (col S) := by
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G S U
    let e := MulAut.conj g
    have he (x : G) : IsConj t x ∧ x ∈ S ↔ IsConj t (e x) ∧ e x ∈ U := by
      have hx : IsConj x (e x) := isConj_iff.mpr ⟨g, rfl⟩
      refine and_congr ⟨fun h => h.trans hx, fun h => h.trans hx.symm⟩ ?_
      change x ∈ (S : Set G) ↔ e x ∈ (U : Set G)
      rw [← hg, Sylow.coe_smul]
      exact Set.smul_mem_smul_set_iff.symm
    exact (Nat.card_congr (e.toEquiv.subtypeEquiv he)).symm
  have hcols : Nat.card (Σ U : Ω, col U) = Nat.card Ω * Nat.card (col S) := by
    rw [Nat.card_sigma]
    simp only [hcol, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card]
    rfl
  have hrows : Nat.card (Σ x : C, row x) = Nat.card C * Nat.card (fixedBy Ω t) := by
    rw [Nat.card_sigma]
    simp only [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card]
    rfl
  exact hcols.symm.trans ((Nat.card_congr swap).symm.trans hrows)

omit [Fact (Nat.Prime 2)] [Fact (Nat.Prime 7)] in
private theorem centralizer_card_of_isConj {t x : G} (htC : Nat.card (Subgroup.centralizer {t}) = 28)
    (hx : IsConj t x) :
    Nat.card (Subgroup.centralizer {x}) = 28 := by
  have hi : (Subgroup.centralizer {t}).index = (Subgroup.centralizer {x}).index := by
    rw [Subgroup.index_centralizer_eq_ncard, Subgroup.index_centralizer_eq_ncard, hx.conjugatesOf_eq]
  have h := (Subgroup.centralizer ({t} : Set G)).card_mul_index
  rw [htC, hi] at h
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
    ((Subgroup.centralizer ({x} : Set G)).card_mul_index.trans h.symm)

omit [Fact (Nat.Prime 7)] in
private theorem sylow_two_card_at_order_one_thousand_eight (hG : Nat.card G = 1008)
    (S : Sylow 2 G) : Nat.card S = 16 := by
  rw [S.card_eq_multiplicity, hG]
  decide +kernel

omit [Fact (Nat.Prime 7)] in
/-- An involution conjugate to an element with centralizer of order 28 has
centralizer of order four in every Sylow two subgroup containing it. -/
theorem order1008_involution_centralizer_sylow_two_card (hG : Nat.card G = 1008) {t : G}
    (ht : orderOf t = 2) (htC : Nat.card (Subgroup.centralizer {t}) = 28)
    (S : Sylow 2 G) (x : S) (hx : IsConj t (x : G)) :
    Nat.card (Subgroup.centralizer ({x} : Set S)) = 4 := by
  let C := Subgroup.centralizer ({x} : Set S)
  have hS := sylow_two_card_at_order_one_thousand_eight hG S
  have hxC := centralizer_card_of_isConj htC hx
  have hxord : orderOf x = 2 :=
    (Subgroup.orderOf_coe x).symm.trans ((conj_orderOf hx).symm.trans ht)
  have hle : C.map S.toSubgroup.subtype ≤ Subgroup.centralizer ({(x : G)} : Set G) := by
    change (Subgroup.centralizer ({x} : Set S)).map S.toSubgroup.subtype ≤
      Subgroup.centralizer {S.toSubgroup.subtype x}
    simpa only [Set.image_singleton] using
      Subgroup.map_centralizer_le_centralizer_image ({x} : Set S) S.toSubgroup.subtype
  have hd28 := Subgroup.card_dvd_of_le hle
  rw [Subgroup.card_map_of_injective S.toSubgroup.subtype_injective, hxC] at hd28
  have hd16 : Nat.card C ∣ 16 := hS ▸ C.card_subgroup_dvd_card
  have hd4 : Nat.card C ∣ 4 := Nat.dvd_gcd hd16 hd28
  have hxmem : x ∈ C := Subgroup.mem_centralizer_singleton_iff.mpr rfl
  have hd2 : 2 ∣ Nat.card C := by
    simpa only [hxord] using C.orderOf_dvd_natCard hxmem
  have hsmall : ∀ n : Fin 5, n.val ∣ 4 → 2 ∣ n.val → n.val = 2 ∨ n.val = 4 := by decide +kernel
  rcases hsmall ⟨Nat.card C, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd4)⟩ hd4 hd2 with
    hC | hC
  · change Nat.card C = 2 at hC
    have hz : 2 ≤ Nat.card (Subgroup.center S) := by
      obtain ⟨k, hk, hk_eq⟩ := IsPGroup.card_center_eq_prime_pow (p := 2) (n := 4) hS (by decide)
      rw [hk_eq]
      exact Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hk
    have hcenter : Subgroup.center S ≤ C := Subgroup.center_le_centralizer _
    have heq : Subgroup.center S = C :=
      Subgroup.eq_of_le_of_card_ge hcenter (by rw [hC]; exact hz)
    have hxz : x ∈ Subgroup.center S := by rw [heq]; exact hxmem
    have hle' : S.toSubgroup ≤ Subgroup.centralizer ({(x : G)} : Set G) := by
      intro y hy
      exact Subgroup.mem_centralizer_singleton_iff.mpr
        (congrArg Subtype.val (Subgroup.mem_center_iff.mp hxz (⟨y, hy⟩ : S)))
    have hd := Subgroup.card_dvd_of_le hle'
    rw [hS, hxC] at hd
    exact ((by decide : ¬ 16 ∣ 28) hd).elim
  · exact hC

omit [Fact (Nat.Prime 2)] [Fact (Nat.Prime 7)] in
private theorem involution_card_le_ten_of_centralizer_four {S : Type} [Group S] [Finite S]
    (hS : Nat.card S = 16) (x : S) (hx : x ^ 2 = 1)
    (hC : Nat.card (Subgroup.centralizer ({x} : Set S)) = 4) :
    ({y : S | y ^ 2 = 1} : Set S).ncard ≤ 10 := by
  let I : Set S := {y : S | y ^ 2 = 1}
  have hsub : I ∩ x • I ⊆ (Subgroup.centralizer ({x} : Set S) : Set S) := by
    rintro z ⟨hz, hy⟩
    obtain ⟨y, hy, rfl⟩ := hy
    change y ^ 2 = 1 at hy
    change (x * y) ^ 2 = 1 at hz
    have hx' : x⁻¹ = x := (eq_inv_of_mul_eq_one_left (by simpa only [pow_two] using hx)).symm
    have hy' : y⁻¹ = y := (eq_inv_of_mul_eq_one_left (by simpa only [pow_two] using hy)).symm
    have hxy : Commute x y := by
      change x * y = y * x
      calc
        _ = (x * y)⁻¹ := eq_inv_of_mul_eq_one_left (by simpa only [pow_two] using hz)
        _ = _ := by rw [mul_inv_rev, hx', hy']
    exact Subgroup.mem_centralizer_singleton_iff.mpr ((Commute.refl x).mul_right hxy).eq.symm
  have hsmall := Set.ncard_le_ncard hsub
  rw [← Nat.card_coe_set_eq (Subgroup.centralizer ({x} : Set S) : Set S)] at hsmall
  change (I ∩ x • I).ncard ≤ Nat.card (Subgroup.centralizer ({x} : Set S)) at hsmall
  rw [hC] at hsmall
  have hbig := Set.ncard_le_card (I ∪ x • I)
  rw [hS] at hbig
  have hsum := Set.ncard_inter_add_ncard_union I (x • I)
  rw [Set.ncard_smul_set] at hsum
  change I.ncard ≤ 10
  omega

/-- When there are 21 or 63 Sylow two subgroups, a centralizer of order 28
for the associated involution forces 63. Each intersection of its
conjugacy class with a Sylow two subgroup is a single class of size four. -/
theorem order1008_involution_incidence (hG : Nat.card G = 1008) (P : Sylow 7 G)
    (hP : Nat.card P = 7) {t : G} (ht : orderOf t = 2)
    (htP : t ∈ Subgroup.centralizer (P : Set G))
    (htC : Nat.card (Subgroup.centralizer {t}) = 28)
    (hnum : Nat.card (Sylow 2 G) = 21 ∨ Nat.card (Sylow 2 G) = 63) :
    Nat.card (Sylow 2 G) = 63 ∧
      ∀ (S : Sylow 2 G), Nat.card {x : S // IsConj t (x : G)} = 4 ∧
        ∀ x y : S, IsConj t (x : G) → IsConj t (y : G) → IsConj x y := by
  have hC : Nat.card (conjugatesOf t) = 36 := by
    have h := (Subgroup.centralizer ({t} : Set G)).card_mul_index
    rw [htC, hG, Subgroup.index_centralizer_eq_ncard, ← Nat.card_coe_set_eq] at h
    omega
  obtain ⟨k, hk⟩ := seven_dvd_sylow_two_fixedBy_card P hP hG htP hnum
  have hmod := fixedBy_card_modEq_two ht
  change Nat.card (Sylow 2 G) % 2 = Nat.card (fixedBy (Sylow 2 G) t) % 2 at hmod
  rw [hk] at hmod
  have hkodd : k % 2 = 1 := by rcases hnum with hn | hn <;> rw [hn] at hmod <;> omega
  have hkpos : 0 < k := by omega
  have hlocal (S : Sylow 2 G) :
      Nat.card {x : S // IsConj t (x : G)} ≤ 10 ∧
      Nat.card (Sylow 2 G) * Nat.card {x : S // IsConj t (x : G)} = 36 * (7 * k) := by
    let e : {x : S // IsConj t (x : G)} ≃ {x : G // IsConj t x ∧ x ∈ S} :=
      { toFun := fun x => ⟨x.val, x.property, x.val.property⟩
        invFun := fun x => ⟨⟨x.val, x.property.2⟩, x.property.1⟩
        left_inv := by rintro ⟨⟨x, hSx⟩, hx⟩; rfl
        right_inv := by rintro ⟨x, hx, hSx⟩; rfl }
    have hi := sylow_two_incidence_count t ht S
    rw [hC, hk, ← Nat.card_congr e] at hi
    have hi_pos : 0 < Nat.card {x : S // IsConj t (x : G)} := by
      by_contra! h
      have hz := Nat.eq_zero_of_le_zero h
      rw [hz, mul_zero] at hi
      omega
    obtain ⟨x⟩ := (Nat.card_pos_iff.mp hi_pos).1
    have hxord : orderOf x.val = 2 :=
      (Subgroup.orderOf_coe x.val).symm.trans ((conj_orderOf x.property).symm.trans ht)
    have hxpow : x.val ^ 2 = 1 := by simpa only [hxord] using pow_orderOf_eq_one x.val
    have hxC := order1008_involution_centralizer_sylow_two_card hG ht htC S x.val x.property
    have hsub : {y : S | IsConj t (y : G)} ⊆ {y : S | y ^ 2 = 1} := by
      intro y hy
      have hyord : orderOf y = 2 :=
        (Subgroup.orderOf_coe y).symm.trans ((conj_orderOf hy).symm.trans ht)
      change y ^ 2 = 1
      simpa only [hyord] using pow_orderOf_eq_one y
    have hcap := (Set.ncard_le_ncard hsub).trans
      (involution_card_le_ten_of_centralizer_four
        (sylow_two_card_at_order_one_thousand_eight hG S) x.val hxpow hxC)
    rw [← Nat.card_coe_set_eq] at hcap
    exact ⟨hcap, hi⟩
  let S : Sylow 2 G := default
  have hn63 : Nat.card (Sylow 2 G) = 63 := by
    rcases hnum with h21 | h63
    · have h := hlocal S
      rw [h21] at h
      omega
    · exact h63
  refine ⟨hn63, fun S => ?_⟩
  obtain ⟨hcap, hi⟩ := hlocal S
  rw [hn63] at hi
  have hf : Nat.card {x : S // IsConj t (x : G)} = 4 := by omega
  refine ⟨hf, fun x y hx hy => ?_⟩
  have hsub : conjugatesOf x ⊆ {z : S | IsConj t (z : G)} := by
    intro z hz
    obtain ⟨a, ha⟩ := isConj_iff.mp hz
    exact hx.trans (isConj_iff.mpr ⟨a, congrArg Subtype.val ha⟩)
  have hxC := order1008_involution_centralizer_sylow_two_card hG ht htC S x hx
  have hxsize : (conjugatesOf x).ncard = 4 := by
    have h := (Subgroup.centralizer ({x} : Set S)).card_mul_index
    rw [hxC, sylow_two_card_at_order_one_thousand_eight hG S, Subgroup.index_centralizer_eq_ncard] at h
    omega
  have heq : conjugatesOf x = {z : S | IsConj t (z : G)} :=
    Set.eq_of_subset_of_ncard_le hsub (by rw [hxsize, ← Nat.card_coe_set_eq]; exact hf.le)
  change y ∈ conjugatesOf x
  rw [heq]
  exact hy

end Erdos1160

/-- info: 'Erdos1160.order1008_involution_incidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1008_involution_incidence
