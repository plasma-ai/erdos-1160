module

public import Erdos1160.TrivialIntersectionSylowInverter
public import Erdos1160.SylowFourInvolutionFusion
import all Erdos1160.Order1980Simple
import Erdos1160.SimpleAbelianSylowTransfer

@[expose] public section

open Subgroup MulAction

namespace Erdos1160.SeedThirteen

theorem order6300_ti_involution (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 6300)
    (P : Sylow 5 G) (hn : Nat.card (Sylow 5 G) = 126)
    (hti : ∀ Q : Sylow 5 G, Q ≠ P → P.toSubgroup ⊓ Q.toSubgroup = ⊥) :
    ∃ t : G, orderOf t = 2 ∧ InvertsSubgroup t P ∧
      (∀ y : G, orderOf y = 2 → IsConj t y) ∧ Nat.card (centralizer ({t} : Set G)) ≤ 12 := by
  classical
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let S : Sylow 2 G := default
  have hS : Nat.card S = 4 ∧ S.index = 1575 := sylow_card_index_of_card_eq_prime_pow_mul S (a := 2) hG (by decide)
  have hP : Nat.card P = 25 := (sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 252) hG (by decide)).1
  let N := normalizer (P : Set G)
  have hN : Nat.card N = 50 := by
    have hh := N.card_mul_index
    change Nat.card N * (normalizer (P : Set G)).index = _ at hh
    rw [← P.card_eq_index_normalizer, hn, hG] at hh
    omega
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := N) 2 (hN ▸ (by decide : 2 ∣ 50))
  let t : G := x
  have ht : orderOf t = 2 := (Subgroup.orderOf_coe x).trans hx
  have hs : t * t = 1 := (pow_two t).symm.trans (ht ▸ pow_orderOf_eq_one t)
  have htP : t ∉ P := fun h => (by decide : ¬ 2 ∣ 25) (ht ▸ hP ▸ P.toSubgroup.orderOf_dvd_natCard h)
  have hpTop : P.toSubgroup ≠ ⊤ := by intro he; rw [he, card_top, hG] at hP; contradiction
  let : IsMulCommutative P := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 5) hP
  have hinv : InvertsSubgroup t P := fun y hy => sylow_abelian_normalizer_involution_inverts P hpTop
    (show Nat.card N = 2 * Nat.card P by rw [hN, hP]) x.property htP hs hy
  have hfus (y : G) (hy : orderOf y = 2) : IsConj t y :=
    isConj_of_orderOf_eq_two_of_noncentral_sylow_four S hS.1
      (noncentral_sylow_normalizer_of_simple S (by rw [hS.1]; decide) (by rw [hS.2]; decide)) ht hy
  refine ⟨t, ht, hinv, hfus, ?_⟩
  have hsize := sylow_card_eq_one_add_mul_orbits_of_ti P hti
  rw [hn, hP] at hsize
  have hb := sylow_inverter_fixed_points_le_orbits P (hP ▸ (by decide : Odd 25)) hinv
  have hb6 : Nat.card (fixedBy (Sylow 5 G) t) ≤ 6 := by omega
  let C := {y : G // IsConj t y ∧ y ∈ N}
  let f (a : P) : C := by
    have h : t * (a : G) = (a : G)⁻¹ * t := mul_inv_eq_iff_eq_mul.mp (hinv a a.property)
    have hsq : ((a : G) * t) ^ 2 = 1 := by
      rw [pow_two]
      calc
        _ = (a : G) * (t * (a : G)) * t := by group
        _ = _ := by rw [h]; group at hs ⊢; exact hs
    have hne : (a : G) * t ≠ 1 := by
      intro he
      exact htP ((P.toSubgroup.inv_mem_iff).mp ((eq_inv_of_mul_eq_one_left he) ▸ a.property))
    exact ⟨(a : G) * t, hfus _ (orderOf_eq_prime hsq hne), N.mul_mem (P.toSubgroup.le_normalizer a.property) x.property⟩
  have hi : Function.Injective f := fun a b he => Subtype.ext (mul_right_cancel (congrArg Subtype.val he))
  have h25 : 25 ≤ Nat.card C := hP ▸ Nat.card_le_card_of_injective f hi
  have hinc := card_sylow_fixedBy_mul_normalizer t P
  change Nat.card C * Nat.card (centralizer ({t} : Set G)) = _ * Nat.card N at hinc
  rw [hN] at hinc
  have hl := (Nat.mul_le_mul_right _ h25).trans_eq hinc
  have hu := hl.trans (Nat.mul_le_mul_right 50 hb6)
  omega

end Erdos1160.SeedThirteen
