module

public import Erdos1160.BoundedActionInventory
public import Erdos1160.OrderEightyOneActionInventory
import Erdos1160.ConjugacyPairImageBound
import Erdos1160.IndexPrimeSubgroupMark
import Erdos1160.Order2268SubgroupAlphabet

/-! # Uniform orbit stabilizer prices for the order-81 actor -/

@[expose] public section

open Equiv Subgroup

namespace Erdos1160.Order25920

theorem card_index_27_subgroups_of_order_81_le (P : Type) [Group P] [Finite P]
    (hp : Nat.card P = 81) : Nat.card {H : Subgroup P // H.index = 27} ≤ 40 := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let A := {x : P // orderOf x = 3}
  let f (a : A) := zpowers a.val
  have hsize := two_mul_card_range_le_of_other_in_fiber f (by
    intro a
    refine ⟨⟨a.val⁻¹, (orderOf_inv a.val).trans a.property⟩, ?_, zpowers_inv⟩
    intro h
    have he : a.val⁻¹ = a.val := congrArg Subtype.val h
    have hs : a.val * a.val = 1 := (congrArg (a.val * ·) he.symm).trans (mul_inv_cancel _)
    have hd := orderOf_dvd_of_pow_eq_one ((pow_two _).trans hs)
    rw [a.property] at hd
    exact (by decide : ¬ 3 ∣ 2) hd)
  have ha : Nat.card A ≤ 81 := hp ▸ Nat.card_le_card_of_injective (fun a : A => a.val) Subtype.val_injective
  have hm (H : {H : Subgroup P // H.index = 27}) : H.val ∈ Set.range f := by
    have h := H.val.card_mul_index
    rw [hp, H.property] at h
    have hH : Nat.card H.val = 3 := by omega
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := H.val) 3 (hH ▸ (dvd_refl _))
    have hxo : orderOf (x : P) = 3 := (Subgroup.orderOf_coe x).trans hx
    exact ⟨⟨x, hxo⟩, eq_of_le_of_card_ge (zpowers_le.mpr x.property)
      (by rw [Nat.card_zpowers, hxo, hH])⟩
  let j (H : {H : Subgroup P // H.index = 27}) : Set.range f := ⟨H.val, hm H⟩
  have hh := Nat.card_le_card_of_injective j (fun a b h => Subtype.ext (congrArg (fun z : Set.range f => z.val) h))
  omega

theorem generic_inventory (A : Type) [Group A] [Finite A] (hA : Nat.card A = 81) :
    Nat.card {H : Subgroup A // H.index = 3} ≤ 40 ∧
      Nat.card {H : Subgroup A // H.index = 9} ≤ 136 := by
  refine ⟨card_index_prime_subgroups_le (a := 4) Nat.prime_three hA (by decide +kernel),?_⟩
  have eq : {H : Subgroup A | H.index = 9} = {H : Subgroup A | Nat.card H = 9} := by
    ext H
    have h := H.card_mul_index
    rw [hA] at h
    change H.index = 9 ↔ Nat.card H = 9
    constructor <;> intro he <;> rw [he] at h <;> omega
  change {H : Subgroup A | H.index = 9}.ncard ≤ 136
  rw [eq]
  exact card_order_nine_subgroups_of_order_eighty_one_le hA

end Erdos1160.Order25920
