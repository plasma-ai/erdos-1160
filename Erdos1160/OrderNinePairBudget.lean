module

import all Erdos1160.Order2268SubgroupAlphabet
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! # Order-nine subgroup counts from constrained generating pairs -/

@[expose] public section

open Subgroup Finset

namespace Erdos1160.Order25920

/-- Each order-nine subgroup contributes at least 48 distinct generating pairs.
A predicate satisfied by all its pairs can restrict the ambient pair count. -/
theorem order_nine_subgroups_mul_48_le {A : Type*} [Group A] [Finite A]
    (good : Subgroup A → Prop) (ok : A → A → Prop)
    (pair : ∀ H : Subgroup A, Nat.card H = 9 → good H → ∀ x y : H, ok x.val y.val) :
    48 * Nat.card {H : Subgroup A // Nat.card H = 9 ∧ good H} ≤
      Nat.card {q : A × A // ok q.1 q.2} := by
  classical
  let S := {H : Subgroup A // Nat.card H = 9 ∧ good H}
  let X (H : S) := {x : H.val // x ≠ 1}
  let Y (H : S) (x : X H) := {y : H.val // zpowers x.val ⊔ zpowers y = ⊤}
  let encode (z : Σ H : S, Σ x : X H, Y H x) : {q : A × A // ok q.1 q.2} :=
    ⟨⟨z.2.1.val.val, z.2.2.val.val⟩, pair z.1.val z.1.property.1 z.1.property.2 _ _⟩
  have hrec (z : Σ H : S, Σ x : X H, Y H x) :
      zpowers (encode z).val.1 ⊔ zpowers (encode z).val.2 = z.1.val := by
    have hh := congrArg (fun K : Subgroup z.1.val => K.map z.1.val.subtype) z.2.2.property
    change zpowers z.2.1.val.val ⊔ zpowers z.2.2.val.val = z.1.val
    simp only [Subgroup.map_sup, MonoidHom.map_zpowers, Subgroup.map_top, range_subtype, Subgroup.coe_subtype] at hh
    exact hh
  have hinj : Function.Injective encode := by
    rintro ⟨H, x, y⟩ ⟨K, u, v⟩ he
    have hsub := (hrec ⟨H, x, y⟩).symm.trans
      ((congrArg (fun p : {q : A × A // ok q.1 q.2} => zpowers p.val.1 ⊔ zpowers p.val.2) he).trans (hrec ⟨K, u, v⟩))
    have hHK : H = K := Subtype.ext hsub
    subst K
    have hxu : x = u := Subtype.ext (Subtype.ext (congrArg (fun p : {q : A × A // ok q.1 q.2} => p.val.1) he))
    subst u
    have hyv : y = v := Subtype.ext (Subtype.ext (congrArg (fun p : {q : A × A // ok q.1 q.2} => p.val.2) he))
    subst v
    rfl
  let : Finite (Subgroup A) := Finite.of_injective (fun K : Subgroup A => (K : Set A)) SetLike.coe_injective
  let : Fintype S := Fintype.ofFinite S
  let (H : S) : Fintype (X H) := Fintype.ofFinite (X H)
  have hX (H : S) : Nat.card (X H) = 8 := by
    have hh := Set.ncard_add_ncard_compl ({1} : Set H.val)
    rw [Set.ncard_singleton] at hh
    change 1 + Nat.card (X H) = Nat.card H.val at hh
    have := H.property.1
    omega
  have hXY (H : S) : 48 ≤ Nat.card (Σ x : X H, Y H x) := by
    rw [Nat.card_sigma]
    have hh : ∑ _x : X H, 6 ≤ ∑ x : X H, Nat.card (Y H x) :=
      sum_le_sum (fun x _ => Erdos1160.card_nine_generating_seconds H.property.1 x.val x.property)
    simpa [← Nat.card_eq_fintype_card, hX H] using hh
  have all : ∑ _H : S, 48 ≤ ∑ H : S, Nat.card (Σ x : X H, Y H x) :=
    sum_le_sum (fun H _ => hXY H)
  have cap := Nat.card_le_card_of_injective encode hinj
  rw [Nat.card_sigma] at cap
  simp only [sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id, ← Nat.card_eq_fintype_card] at all
  change 48 * Nat.card S ≤ _
  omega

end Erdos1160.Order25920
