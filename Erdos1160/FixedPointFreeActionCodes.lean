module

public import Erdos1160.FixedPointFreeActionOrbit
public import Erdos1160.IndexPrimeSubgroupMark
import Erdos1160.ConjugacyPairImageBound

@[expose] public section

open Equiv Subgroup

namespace Erdos1160

private theorem card_except_point {X : Type} [Finite X] (x : X) :
    Nat.card {y : X // y ≠ x} = Nat.card X - 1 := by
  classical
  have h := Nat.card_congr (Equiv.optionSubtypeNe x)
  rw [Finite.card_option] at h
  omega

theorem card_pointedCosetEmbedding_le {P X : Type} [Group P] [Finite P] [Finite X] (H : Subgroup P) (x : X) :
    Nat.card (PointedCosetEmbedding H x) ≤ (Nat.card X - 1).descFactorial (H.index - 1) := by
  classical
  let q : P ⧸ H := QuotientGroup.mk 1
  let U := {y : P ⧸ H // y ≠ q}
  let W := {y : X // y ≠ x}
  let j (f : PointedCosetEmbedding H x) : U ↪ W :=
    ⟨fun y => ⟨f.val y.val, fun h => y.property (f.val.injective (h.trans f.property.symm))⟩,
      fun a b h => Subtype.ext (f.val.injective (congrArg Subtype.val h))⟩
  have hi : Function.Injective j := by
    intro a b he
    apply Subtype.ext
    apply Function.Embedding.ext
    intro y
    by_cases hy : y = q
    · subst y
      exact a.property.trans b.property.symm
    · exact congrArg (fun e : U ↪ W => (e ⟨y,hy⟩).val) he
  let : Fintype U := Fintype.ofFinite _
  let : Fintype W := Fintype.ofFinite _
  have hh := Nat.card_le_card_of_injective j hi
  rw [Nat.card_eq_fintype_card (α := U ↪ W), Fintype.card_embedding_eq, Fintype.card_eq_nat_card, Fintype.card_eq_nat_card] at hh
  exact hh.trans_eq (by rw [show Nat.card U = H.index - 1 from (card_except_point q).trans (congrArg (· - 1) (index_eq_card H).symm),
    show Nat.card W = Nat.card X - 1 from card_except_point x])

theorem card_index_nine_subgroups_of_order_twenty_seven_le (P : Type) [Group P] [Finite P]
    (hp : Nat.card P = 27) : Nat.card {H : Subgroup P // H.index = 9} ≤ 13 := by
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
  have ha : Nat.card A ≤ 27 := hp ▸ Nat.card_le_card_of_injective (fun a : A => a.val) Subtype.val_injective
  have hm (H : {H : Subgroup P // H.index = 9}) : H.val ∈ Set.range f := by
    have h := H.val.card_mul_index
    rw [hp, H.property] at h
    have hH : Nat.card H.val = 3 := by omega
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := H.val) 3 (hH ▸ (dvd_refl _))
    have hxo : orderOf (x : P) = 3 := (Subgroup.orderOf_coe x).trans hx
    exact ⟨⟨x, hxo⟩, eq_of_le_of_card_ge (zpowers_le.mpr x.property)
      (by rw [Nat.card_zpowers, hxo, hH])⟩
  let j (H : {H : Subgroup P // H.index = 9}) : Set.range f := ⟨H.val, hm H⟩
  have hh := Nat.card_le_card_of_injective j (fun a b h => Subtype.ext (congrArg (fun z : Set.range f => z.val) h))
  omega

end Erdos1160
