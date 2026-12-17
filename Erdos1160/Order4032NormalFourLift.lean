module

public import Erdos1160.Order4032LocalDegree
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Subgroup.Simple

import Erdos1160.OrderSeventyTwoLift
import Erdos1160.SelfCentralizingOddHall
import Erdos1160.SymmetricFourKleinStabilizerAction
import Mathlib.GroupTheory.Commutator.Basic

/-! # The relative centralizer of the lifted Klein four subgroup -/

@[expose] public section

open Equiv Subgroup

namespace Erdos1160

private theorem order4032_centralizer_symmetric_four_klein :
    centralizer (symmetricFourKlein : Set (Perm (Fin 4))) = symmetricFourKlein := by
  let V := symmetricFourKlein
  let : V.Normal := symmetric_four_klein_normal
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : IsMulCommutative V := IsPGroup.isMulCommutative_of_card_eq_prime_sq
    (p := 2) symmetric_four_klein_card
  let α := MulAut.conjNormal (H := V)
  let T := MulAction.stabilizer (Perm (Fin 4)) (0 : Fin 4)
  let : Finite α.range := Finite.of_surjective α.rangeRestrict α.rangeRestrict_surjective
  have hi : Function.Injective (fun t : T => α.rangeRestrict t.val) := fun a b h =>
    symmetric_four_point_stabilizer_conj_klein_injective (congrArg Subtype.val h)
  have h6 : 6 ≤ Nat.card α.range :=
    symmetric_four_point_stabilizer_card ▸ Nat.card_le_card_of_injective _ hi
  have hmul := Nat.mul_le_mul_left (Nat.card α.ker) h6
  rw [Subgroup.card_ker_mul_card_range, Nat.card_perm, Nat.card_fin,
    show (4 : ℕ).factorial = 24 by decide] at hmul
  have hker : α.ker = centralizer (V : Set (Perm (Fin 4))) := conjNormal_ker_eq_centralizer V
  rw [hker] at hmul
  apply (eq_of_le_of_card_ge V.le_centralizer ?_).symm
  rw [show Nat.card V = 4 from symmetric_four_klein_card]
  omega

private theorem order4032_normal_four_and_centralizer {J : Type*} [Group J] [Finite J]
    (hJ : Nat.card J = 72) (f : J →* Perm (Fin 4)) (hf : Function.Surjective f)
    (hk : Nat.card f.ker = 3) :
    ∃ R : Subgroup J, R.Normal ∧ Nat.card R = 4 ∧
      f.ker ≤ centralizer (R : Set J) ∧ Nat.card (centralizer (R : Set J)) = 12 := by
  classical
  obtain ⟨R, hn, hr, hRV⟩ := order_seventy_two_normal_four_of_symmetric_quotient hJ f hf hk
  let : R.Normal := hn
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : IsMulCommutative R := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) hr
  have hdis : Disjoint f.ker R := disjoint_of_coprime_natCard (by rw [hk, hr]; decide)
  have hcent : f.ker ≤ centralizer (R : Set J) :=
    commutator_eq_bot_iff_le_centralizer.mp (commutator_eq_bot_of_disjoint hdis)
  refine ⟨R, hn, hr, hcent, ?_⟩
  let φ := f.comp R.subtype
  have hφ : Function.Injective φ := by
    apply (MonoidHom.ker_eq_bot_iff φ).mp
    refine le_antisymm ?_ bot_le
    intro x hx
    apply mem_bot.mpr
    apply Subtype.ext
    exact disjoint_def.mp hdis (show x.val ∈ f.ker from hx) x.property
  have hrcard : Nat.card (R.map f) = 4 := by
    have he := Nat.card_congr (MonoidHom.ofInjective hφ).toEquiv
    change Nat.card R = Nat.card (f.comp R.subtype).range at he
    rw [MonoidHom.range_comp, Subgroup.range_subtype] at he
    exact he.symm.trans hr
  have hmap : R.map f = symmetricFourKlein := eq_of_le_of_card_ge
    (Subgroup.map_le_iff_le_comap.mpr hRV) (by rw [hrcard, symmetric_four_klein_card])
  let C := centralizer (R : Set J)
  have him : C.map f ≤ symmetricFourKlein := by
    have hh := map_centralizer_le_centralizer_image (R : Set J) f
    rw [← coe_map, hmap, order4032_centralizer_symmetric_four_klein] at hh
    exact hh
  let U := symmetricFourKlein.comap f
  have hCU : C ≤ U := Subgroup.map_le_iff_le_comap.mp him
  have hidx := symmetricFourKlein.card_mul_index
  rw [symmetric_four_klein_card, Nat.card_perm, Nat.card_fin,
    show (4 : ℕ).factorial = 24 by decide] at hidx
  have hUi : U.index = 6 := (symmetricFourKlein.index_comap_of_surjective hf).trans (by omega)
  have hu := U.card_mul_index
  rw [hUi, hJ] at hu
  have hle := Subgroup.card_le_of_le hCU
  have h3 : 3 ∣ Nat.card C := hk ▸ Subgroup.card_dvd_of_le hcent
  have h4 : 4 ∣ Nat.card C := hr ▸ Subgroup.card_dvd_of_le R.le_centralizer
  have h12 := Nat.lcm_dvd h3 h4
  rw [show Nat.lcm 3 4 = 12 by decide] at h12
  have hlo := Nat.le_of_dvd (Nat.card_pos (α := C)) h12
  change Nat.card C = 12
  omega

/-- An order-72 subgroup with symmetric quotient by its order-three line
contains the normal four subgroup used in the index bound. -/
theorem order4032_exists_normal_four_of_symmetric_quotient {G : Type*} [Group G] [Finite G]
    (H L : Subgroup G) (hH : Nat.card H = 72) (hL : Nat.card L = 3) (hLH : L ≤ H)
    (f : H →* Perm (Fin 4)) (hf : Function.Surjective f) (hk : f.ker = L.subgroupOf H) :
    ∃ E : Subgroup G, Nat.card E = 4 ∧ H ≤ normalizer (E : Set G) ∧
      L ≤ centralizer (E : Set G) ∧ IsMulCommutative E ∧
      Nat.card ((centralizer (E : Set G) ⊓ H) : Subgroup G) = 12 := by
  have h3 : Nat.card f.ker = 3 := by
    rw [hk]
    exact (Nat.card_congr (subgroupOfEquivOfLe hLH).toEquiv).trans hL
  obtain ⟨R, hn, hr, hc, h12⟩ := order4032_normal_four_and_centralizer hH f hf h3
  let : R.Normal := hn
  let E := R.map H.subtype
  have he : Nat.card E = 4 := (Subgroup.card_map_of_injective H.subtype_injective).trans hr
  have hHE : H ≤ normalizer (E : Set G) := by
    have hi := Subgroup.le_normalizer_map (H := R) H.subtype
    simpa only [R.normalizer_eq_top, Subgroup.map_top, Subgroup.range_subtype] using hi
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨E, he, hHE, ?_, IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) he, ?_⟩
  · intro x hx
    have hxk : (⟨x, hLH hx⟩ : H) ∈ f.ker := by
      rw [hk]
      exact hx
    rintro _ ⟨y, hy, rfl⟩
    exact congrArg Subtype.val (hc hxk y hy)
  · have hsub : (centralizer (E : Set G)).subgroupOf H = centralizer (R : Set H) := by
      ext x
      constructor
      · intro hx y hy
        exact Subtype.ext (hx y.val (show y.val ∈ E from ⟨y, hy, rfl⟩))
      · intro hx
        rintro _ ⟨y, hy, rfl⟩
        exact congrArg Subtype.val (hx y hy)
    rw [← Subgroup.subgroupOf_map_subtype, hsub, Subgroup.card_map_of_injective H.subtype_injective]
    exact h12

theorem order4032_small_index_of_symmetric_quotient {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    (hG : Nat.card G = 4032) (H L : Subgroup G) (hH : Nat.card H = 72) (hL : Nat.card L = 3)
    (hLH : L ≤ H) (f : H →* Perm (Fin 4)) (hf : Function.Surjective f)
    (hk : f.ker = L.subgroupOf H) : Order4032SmallIndex G := by
  obtain ⟨E, hE, hHE, hLE, hc, h12⟩ :=
    order4032_exists_normal_four_of_symmetric_quotient H L hH hL hLH f hf hk
  exact order4032_small_index_of_normal_four_centralizer hG H E L hH hE hL hHE hLE hc h12

end Erdos1160
