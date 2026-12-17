module

public import Erdos1160.Order4928EvenNormalizer
import all Erdos1160.RepeatedPrimeCycleNormalizer
import all Erdos1160.Order1260SimpleDivisors
import Erdos1160.PrimeSylowNormalizerIncidence
import all Erdos1160.PrimeSylowNormalizerIncidence

/-! # A Sylow-eleven normalizer at order 4928 contains an element of order four -/

@[expose] public section

open Equiv Subgroup MulAction

namespace Erdos1160.Order4928

local instance order4928FourPrimeEleven : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance order4928FourPrimeTwo : Fact (Nat.Prime 2) := ⟨by decide⟩

private theorem four_in_odd_index {A : Type*} [Group A] [Finite A] (J : Subgroup A)
    (hi : ¬ 2 ∣ J.index) (w : A) (hw : orderOf w = 4) :
    ∃ y : J, orderOf y = 4 := by
  let W := zpowers w
  have hW : IsPGroup 2 W := IsPGroup.of_card ((Nat.card_zpowers w).trans hw : Nat.card W = 2 ^ 2)
  have hfix := hW.nonempty_fixed_point_of_prime_not_dvd_card (A ⧸ J) hi
  obtain ⟨x, hx⟩ := hfix
  induction x using Quotient.inductionOn' with
  | _ b =>
    have h := hx (⟨w, mem_zpowers w⟩ : W)
    have hm : b⁻¹ * (w * b) ∈ J := QuotientGroup.eq.mp h.symm
    let y := MulAut.conj b⁻¹ w
    have hy : y ∈ J := by simpa [y, MulAut.conj_apply, mul_assoc] using hm
    exact ⟨⟨y, hy⟩, (Subgroup.orderOf_coe (⟨y, hy⟩ : J)).symm.trans
      ((orderOf_injective (MulAut.conj b⁻¹).toMonoidHom (MulAut.conj b⁻¹).injective w).trans hw)⟩

theorem eleven_normalizer {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hG : Nat.card G = 4928) (hns : ¬ Group.IsSolvable G) (P : Sylow 11 G) :
    Nat.card P = 11 ∧ Nat.card (Sylow 11 G) = 56 ∧ Nat.card (normalizer (P : Set G)) = 88 := by
  obtain ⟨hP, hN, hd, ht⟩ := actual_incidence_conditions (a := 448) 1 (by decide : 2 < 4928)
    hG (by decide) (by decide) hns P
  have h : ∀ r ∈ (448 : ℕ).divisors, primeSylowIncidenceConditions 1 4928 11 r → r = 56 := by
    decide +kernel
  have hr := h _ hd ht
  exact ⟨hP, hr, by simpa only [hr] using hN⟩

theorem exists_order_four {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hG : Nat.card G = 4928) (hns : ¬ Group.IsSolvable G) (P : Sylow 11 G) :
    ∃ g : normalizer (P : Set G), orderOf g = 4 := by
  classical
  obtain ⟨hP, hr, hH⟩ := eleven_normalizer hG hns P
  let X := Sylow 11 G
  let : Fintype X := Fintype.ofFinite X
  let f := MulAction.toPermHom G X
  let H := normalizer (P : Set G)
  have hf : Function.Injective f := injective_sylow_action_of_simple (by rw [hr]; decide)
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := P) 11 (by rw [hP])
  have hz' : orderOf (z : G) = 11 := (Subgroup.orderOf_coe z).trans hz
  have hzp : zpowers (z : G) = (P : Subgroup G) := eq_of_le_of_card_ge
    (zpowers_le.mpr z.property) (by rw [Nat.card_zpowers, hz', hP])
  let s := f z
  have hord : orderOf s = 11 := (orderOf_injective f hf _).trans hz'
  let C := zpowers s
  let N := normalizer (C : Set (Perm X))
  have hmap : P.toSubgroup.map f = C := (congrArg (Subgroup.map f) hzp.symm).trans (MonoidHom.map_zpowers f _)
  have hfix : Function.fixedPoints s = {P} := by
    ext Q
    change (z : G) • Q = Q ↔ Q = P
    constructor
    · intro he
      have hle : (P : Subgroup G) ≤ normalizer (Q : Set G) := by
        rw [← hzp]
        exact zpowers_le.mpr (Sylow.smul_eq_iff_mem_normalizer.mp he)
      have hi := P.isPGroup'.inf_normalizer_sylow Q
      rw [inf_of_le_left hle] at hi
      exact Sylow.ext (P.is_maximal' Q.isPGroup' (hi.le.trans inf_le_right))
    · rintro rfl
      exact Sylow.smul_eq_iff_mem_normalizer.mpr (Subgroup.le_normalizer z.property)
  have hc : Fintype.card X = 56 := Nat.card_eq_fintype_card.symm.trans hr
  have hfc : Nat.card (Function.fixedPoints s) = 1 := by rw [hfix]; simp
  obtain ⟨w, hwN, hwe, hwo⟩ := exists_even_order_four_normalizer s hord hc hfc
  let u := Perm.sign.comp N.subtype
  let A := u.ker
  let w' : A := ⟨⟨w, hwN⟩, hwe⟩
  have hwo' : orderOf w' = 4 := (Subgroup.orderOf_coe w').symm.trans
    ((Subgroup.orderOf_coe (w' : N)).symm.trans hwo)
  have hsub : H.map f ≤ N := by
    rw [show N = normalizer (C : Set (Perm X)) from rfl, ← hmap]
    exact Subgroup.le_normalizer_map f
  let j : H →* A :=
    { toFun := fun b => ⟨⟨f b, hsub ⟨b, b.property, rfl⟩⟩,
        sign_eq_one_of_simple_of_two_lt_card (by rw [hG]; decide) f b⟩
      map_one' := Subtype.ext (Subtype.ext f.map_one)
      map_mul' := fun a b => Subtype.ext (Subtype.ext (f.map_mul a b)) }
  have hj : Function.Injective j := fun _ _ h => Subtype.ext (hf (congrArg (fun t : A => ((t : N) : Perm X)) h))
  have hJ : Nat.card j.range = 88 := (Nat.card_congr (MonoidHom.ofInjective hj).toEquiv).symm.trans hH
  have hA : Nat.card A * 2 ∣ 11 ^ 5 * (5 : ℕ).factorial * (11 - 1) :=
    repeated_prime_cycles_normalizer (k := 5) s hord (by decide) hc hfc
  have hi : ¬ 2 ∣ j.range.index := by
    rintro ⟨k, hk⟩
    rw [← j.range.card_mul_index, hJ, hk] at hA
    have hd : 352 ∣ 88 * (2 * k) * 2 := ⟨k, by ring⟩
    exact (by decide : ¬ 352 ∣ 11 ^ 5 * (5 : ℕ).factorial * (11 - 1)) (hd.trans hA)
  obtain ⟨y, hy⟩ := four_in_odd_index j.range hi w' hwo'
  obtain ⟨b, hb⟩ := y.property
  exact ⟨b, (orderOf_injective j hj b).symm.trans (hb ▸ (Subgroup.orderOf_coe y).trans hy)⟩

end Erdos1160.Order4928
