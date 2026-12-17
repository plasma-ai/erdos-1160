module

public import Erdos1160.Order1040InvolutionIncidence

import Mathlib.GroupTheory.Subgroup.Center

/-!
# The involution budget at a Sylow five normalizer
-/

@[expose] public section

open MulAction Subgroup

namespace Erdos1160

variable {G : Type*} [Group G] [Finite G]

private theorem card_centralizer_eq_of_isConj {t x : G} (h : IsConj t x) :
    Nat.card (centralizer ({t} : Set G)) = Nat.card (centralizer ({x} : Set G)) := by
  have hi : (centralizer ({t} : Set G)).index = (centralizer ({x} : Set G)).index := by
    rw [Subgroup.index_centralizer_eq_ncard, Subgroup.index_centralizer_eq_ncard, h.conjugatesOf_eq]
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero index_ne_zero_of_finite)
    ((centralizer ({t} : Set G)).card_mul_index.trans
      (hi.symm ▸ (centralizer ({x} : Set G)).card_mul_index.symm))

variable [IsSimpleGroup G]

private theorem order1040_exists_involution_centralizer_eight [Fact (Nat.Prime 5)]
    (hG : Nat.card G = 1040) : ∃ x : G, orderOf x = 2 ∧ Nat.card (centralizer ({x} : Set G)) = 8 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  let P : Sylow 13 G := default
  let N := normalizer (P : Set G)
  have hN : Nat.card N = 26 := order1040_simple_card_normalizer_thirteen hG P
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := N) 2 (by rw [hN]; decide)
  have ht : orderOf (x : G) = 2 := (orderOf_coe x).trans hx
  exact ⟨x, ht,
    order1040_simple_sylow_thirteen_normalizer_involution_centralizer hG P ht x.property⟩

private theorem order1040_exists_involution_centralizer_sixteen [Fact (Nat.Prime 5)]
    (hG : Nat.card G = 1040) : ∃ x : G, orderOf x = 2 ∧ Nat.card (centralizer ({x} : Set G)) = 16 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 2 G := default
  have hP : Nat.card P = 16 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 4) (k := 65) hG (by decide)).1
  let : Nontrivial P := Finite.one_lt_card_iff_nontrivial.mp (hP.symm ▸ (by decide : 1 < 16))
  let : Nontrivial (center P) := P.isPGroup'.center_nontrivial
  obtain ⟨n, hn, hncard⟩ := (P.isPGroup'.to_subgroup (center P)).nontrivial_iff_card.mp inferInstance
  have hzdiv : 2 ∣ Nat.card (center P) := hncard ▸ dvd_pow_self 2 hn.ne'
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := center P) 2 hzdiv
  let t : G := ((z : P) : G)
  have ht : orderOf t = 2 :=
    ((orderOf_coe (z : P)).trans (orderOf_coe z)).trans hz
  let C := centralizer ({t} : Set G)
  have hPC : (P : Subgroup G) ≤ C := by
    intro x hx
    apply mem_centralizer_singleton_iff.mpr
    exact congrArg (fun y : P => (y : G)) (mem_center_iff.mp z.property ⟨x, hx⟩)
  have hdiv : 16 ∣ Nat.card C := hP ▸ card_dvd_of_le hPC
  refine ⟨t, ht, ?_⟩
  rcases order1040_simple_involution_centralizer_cases hG ht with h | h
  · exact Nat.dvd_antisymm h.1 hdiv
  · exact ((by decide : ¬ 16 ∣ 40) (hdiv.trans h.2.1)).elim

/-- The conjugacy class budget forces exactly twenty noncentralizing involutions,
and a unique centralizing one whose centralizer is the whole Sylow five normalizer. -/
theorem order1040_involution_budget [Fact (Nat.Prime 5)] (hG : Nat.card G = 1040)
    (P : Sylow 5 G) :
    Nat.card (NoncentralizingNormalizerInvolution (P : Subgroup G)) = 20 ∧
      ∃ y : G, orderOf y = 2 ∧ y ∈ centralizer (P : Set G) ∧
        centralizer ({y} : Set G) = normalizer (P : Set G) ∧
        ∀ x : G, orderOf x = 2 → x ∈ centralizer (P : Set G) → x = y := by
  classical
  let I := NoncentralizingNormalizerInvolution (P : Subgroup G)
  let c (x : G) := Nat.card (centralizer ({x} : Set G))
  let A (x : G) : Set I := {y | IsConj x (y : G)}
  have hclass (x : G) (hx : orderOf x = 2) : (A x).ncard * c x =
      40 * (Nat.card (fixedBy (Sylow 5 G) x) -
        Nat.card {Q : Sylow 5 G // x ∈ centralizer (Q : Set G)}) := by
    rw [← Nat.card_coe_set_eq]
    exact order1040_card_noncentralizing_class_mul_centralizer hG hx P
  have hdis (x y : G) (hxy : c x ≠ c y) : Disjoint (A x) (A y) :=
    Set.disjoint_left.mpr (fun z hx hy =>
      hxy ((card_centralizer_eq_of_isConj hx).trans (card_centralizer_eq_of_isConj hy).symm))
  have hN := order1040_simple_card_normalizer_five hG P
  have hP := (sylowFive_card_index_of_order1040 hG P).1
  have hcap : Nat.card I ≤ 20 := (card_noncentralizing_normalizer_involution_le_twenty _ hP hN).1
  obtain ⟨t, ht, htC⟩ := order1040_exists_involution_centralizer_eight hG
  have htC' : c t = 8 := htC
  obtain ⟨z, hz, hzC⟩ := order1040_exists_involution_centralizer_sixteen hG
  have hzC' : c z = 16 := hzC
  obtain ⟨y, hy, hyP⟩ := exists_centralizing_involution_of_sylow_five_normalizer_order_forty P hP hN
  have hty : c t ≠ c y := by
    have hle : (P : Subgroup G) ≤ centralizer ({y} : Set G) :=
      fun x hx => mem_centralizer_singleton_iff.mpr (hyP x hx)
    have hd : 5 ∣ c y := hP ▸ card_dvd_of_le hle
    intro he
    rw [← he, htC'] at hd
    exact (by decide : ¬ 5 ∣ 8) hd
  have hzy : c z ≠ c y := by
    have hle : (P : Subgroup G) ≤ centralizer ({y} : Set G) :=
      fun x hx => mem_centralizer_singleton_iff.mpr (hyP x hx)
    have hd : 5 ∣ c y := hP ▸ card_dvd_of_le hle
    intro he
    rw [← he, hzC'] at hd
    exact (by decide : ¬ 5 ∣ 16) hd
  have htz : c t ≠ c z := by rw [htC', hzC']; decide
  have hdisTZ := hdis t z htz
  have hdisY : Disjoint (A t ∪ A z) (A y) :=
    disjoint_sup_left.mpr ⟨hdis t y hty, hdis z y hzy⟩
  have hsumTZ : (A t).ncard + (A z).ncard ≤ 20 := by
    rw [← Set.ncard_union_eq hdisTZ]
    exact (Set.ncard_le_card _).trans hcap
  have hsum : (A t).ncard + (A z).ncard + (A y).ncard ≤ Nat.card I := by
    rw [← Set.ncard_union_eq hdisTZ, ← Set.ncard_union_eq hdisY]
    exact Set.ncard_le_card _
  have hzero (x : G) (hx : orderOf x = 2) (hc : c x = 8 ∨ c x = 16) :
      Nat.card {Q : Sylow 5 G // x ∈ centralizer (Q : Set G)} = 0 := by
    rcases order1040_simple_involution_centralizer_cases hG hx with h | h
    · exact h.2
    · have hd : 5 ∣ c x := h.1
      rcases hc with hc | hc
      · exact ((by decide : ¬ 5 ∣ 8) (hc ▸ hd)).elim
      · exact ((by decide : ¬ 5 ∣ 16) (hc ▸ hd)).elim
  have htCount : (A t).ncard = 10 := by
    have h := hclass t ht
    rw [htC', hzero t ht (Or.inl htC'), Nat.sub_zero] at h
    have hle := (Set.ncard_le_card (A t)).trans hcap
    rcases order1040_simple_card_fixedBy_sylow_five hG ht with hfix | hfix <;>
      rw [hfix] at h <;> omega
  have hzCount : (A z).ncard = 5 := by
    have h := hclass z hz
    rw [hzC', hzero z hz (Or.inr hzC'), Nat.sub_zero] at h
    rcases order1040_simple_card_fixedBy_sylow_five hG hz with hfix | hfix <;>
      rw [hfix] at h <;> omega
  obtain ⟨hyCount, hyNorm⟩ := order1040_simple_involution_centralizes_unique_sylow_five hG hy P hyP
  have hyFix := order1040_simple_card_fixedBy_sylow_five_of_centralizes hG hy P hyP
  have hyEq : (A y).ncard * c y = 200 := by
    rw [hclass y hy, hyCount, hyFix]
  have hyUpper : c y ≤ 40 := hN ▸ card_le_of_le hyNorm
  have hyLocal : (A y).ncard = 5 := by
    have haLE : (A y).ncard ≤ 5 := by omega
    have hprod := Nat.mul_le_mul_left (A y).ncard hyUpper
    rw [hyEq] at hprod
    omega
  have hyC : c y = 40 := by rw [hyLocal] at hyEq; omega
  have hYeq : centralizer ({y} : Set G) = normalizer (P : Set G) :=
    eq_of_le_of_card_ge hyNorm (hN.symm ▸ hyC.ge)
  have hsat : Nat.card I = 20 := by omega
  have hu : A t ∪ A z ∪ A y = Set.univ := by
    apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
    rw [Set.ncard_univ, hsat, Set.ncard_union_eq hdisY, Set.ncard_union_eq hdisTZ,
      htCount, hzCount, hyLocal]
  refine ⟨hsat, y, hy, hyP, hYeq, ?_⟩
  intro x hx hxP
  obtain ⟨hxCount, _⟩ := order1040_simple_involution_centralizes_unique_sylow_five hG hx P hxP
  have hxEq : (A x).ncard * c x = 200 := by
    rw [hclass x hx, hxCount, order1040_simple_card_fixedBy_sylow_five_of_centralizes hG hx P hxP]
  have hxPos : 0 < Nat.card (A x) := by
    rw [Nat.card_coe_set_eq]
    by_contra! hn
    simp [Nat.eq_zero_of_le_zero hn] at hxEq
  obtain ⟨w⟩ := (Nat.card_pos_iff.mp hxPos).1
  have hw : w.val ∈ A t ∪ A z ∪ A y := hu.symm ▸ Set.mem_univ w.val
  have hxDiv : 5 ∣ c x := hP ▸ card_dvd_of_le (show (P : Subgroup G) ≤ centralizer ({x} : Set G) from
    fun a ha => mem_centralizer_singleton_iff.mpr (hxP a ha))
  have hxy : IsConj y x := by
    rcases hw with (hw | hw) | hw
    · have hc := card_centralizer_eq_of_isConj ((show IsConj t (w.val : G) from hw).trans
        (show IsConj x (w.val : G) from w.property).symm)
      change c t = c x at hc
      rw [← hc, htC'] at hxDiv
      exact ((by decide : ¬ 5 ∣ 8) hxDiv).elim
    · have hc := card_centralizer_eq_of_isConj ((show IsConj z (w.val : G) from hw).trans
        (show IsConj x (w.val : G) from w.property).symm)
      change c z = c x at hc
      rw [← hc, hzC'] at hxDiv
      exact ((by decide : ¬ 5 ∣ 16) hxDiv).elim
    · exact (show IsConj y (w.val : G) from hw).trans
        (show IsConj x (w.val : G) from w.property).symm
  let Y := {a : G // IsConj y a ∧ a ∈ centralizer (P : Set G)}
  have hySingleton : Nat.card Y = 1 := by
    have h := order1040_card_centralizing_class_mul_centralizer hG y P
    change Nat.card Y * c y = 40 * _ at h
    rw [hyC, hyCount] at h
    omega
  let : Subsingleton Y := Finite.card_le_one_iff_subsingleton.mp hySingleton.le
  exact congrArg Subtype.val
    (Subsingleton.elim (⟨x, hxy, hxP⟩ : Y) (⟨y, IsConj.refl y, hyP⟩ : Y))

end Erdos1160

/-- info: 'Erdos1160.order1040_involution_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1040_involution_budget
