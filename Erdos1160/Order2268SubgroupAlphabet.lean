module

public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.BigOperators

/-!
# Small subgroups of a group of order 81

Every nonidentity element in a group of order nine occurs first in at least
six ordered generating pairs. Pairs generating distinct subgroups are disjoint.
-/

@[expose] public section

open Subgroup Finset

namespace Erdos1160

private theorem nine_subgroup_card_cases {H : Type*} [Group H] [Finite H] (hH : Nat.card H = 9)
    (D : Subgroup H) : Nat.card D = 1 ∨ Nat.card D = 3 ∨ Nat.card D = 9 := by
  have hh : ∀ i ∈ (9 : ℕ).divisors, i = 1 ∨ i = 3 ∨ i = 9 := by decide +kernel
  exact hh _ (Nat.mem_divisors.mpr ⟨hH ▸ D.card_subgroup_dvd_card, by decide⟩)

private theorem card_nine_generating_seconds {H : Type*} [Group H] [Finite H]
    (hH : Nat.card H = 9) (x : H) (hx : x ≠ 1) :
    6 ≤ Nat.card {y : H // zpowers x ⊔ zpowers y = ⊤} := by
  classical
  let D := zpowers x
  let Y := {y : H // zpowers x ⊔ zpowers y = ⊤}
  by_cases ht : D = ⊤
  · let toY (y : H) : Y := ⟨y, by change D ⊔ zpowers y = ⊤; rw [ht, top_sup_eq]⟩
    have hi : Function.Injective toY := fun _ _ he => congrArg Subtype.val he
    have hh := Nat.card_le_card_of_injective toY hi
    rw [hH] at hh
    exact (by decide : 6 ≤ 9).trans hh
  have hd : Nat.card D = 3 := by
    rcases nine_subgroup_card_cases hH D with h | h | h
    · have he := (eq_bot_iff_card _).mpr h
      exact (hx (mem_bot.mp (he ▸ (mem_zpowers x)))).elim
    · exact h
    · exact (ht (eq_top_of_card_eq _ (h.trans hH.symm))).elim
  have hg (y : H) (hy : y ∉ D) : D ⊔ zpowers y = ⊤ := by
    let K := D ⊔ zpowers y
    have hlt : D < K := lt_of_le_of_ne le_sup_left (by
      intro h
      exact hy (h.symm ▸ (show y ∈ K from (show zpowers y ≤ K from le_sup_right) (mem_zpowers y))))
    have hltcard := card_lt_of_lt hlt
    rcases nine_subgroup_card_cases hH K with h | h | h
    · omega
    · omega
    · exact eq_top_of_card_eq _ (h.trans hH.symm)
  let toY (y : {w : H // w ∉ D}) : Y := ⟨y.val, hg y y.property⟩
  have hi : Function.Injective toY := fun _ _ he => Subtype.ext (congrArg (fun z : Y => z.val) he)
  have hU := Set.ncard_add_ncard_compl (D : Set H)
  change Nat.card D + Nat.card {w : H // w ∉ D} = Nat.card H at hU
  have hh := Nat.card_le_card_of_injective toY hi
  exact (show 6 ≤ Nat.card {w : H // w ∉ D} by omega).trans hh

theorem card_order_nine_subgroups_of_order_eighty_one_le
    {A : Type*} [Group A] [Finite A] (hA : Nat.card A = 81) :
    Nat.card {H : Subgroup A // Nat.card H = 9} ≤ 136 := by
  classical
  let S := {H : Subgroup A // Nat.card H = 9}
  let X (H : S) := {x : H.val // x ≠ 1}
  let Y (H : S) (x : X H) := {y : H.val // zpowers x.val ⊔ zpowers y = ⊤}
  let encode (z : Σ H : S, Σ x : X H, Y H x) : A × A :=
    ⟨z.2.1.val.val, z.2.2.val.val⟩
  have hrec (z : Σ H : S, Σ x : X H, Y H x) :
      zpowers (encode z).1 ⊔ zpowers (encode z).2 = z.1.val := by
    have hh := congrArg (fun K : Subgroup z.1.val => K.map z.1.val.subtype) z.2.2.property
    change zpowers z.2.1.val.val ⊔ zpowers z.2.2.val.val = z.1.val
    simp only [Subgroup.map_sup, MonoidHom.map_zpowers, Subgroup.map_top, range_subtype, Subgroup.coe_subtype] at hh
    exact hh
  have hinj : Function.Injective encode := by
    rintro ⟨H, x, y⟩ ⟨K, u, v⟩ he
    have hsub := (hrec ⟨H, x, y⟩).symm.trans
      ((congrArg (fun p : A × A => zpowers p.1 ⊔ zpowers p.2) he).trans (hrec ⟨K, u, v⟩))
    have hHK : H = K := Subtype.ext hsub
    subst K
    have hxu : x = u := Subtype.ext (Subtype.ext (congrArg Prod.fst he))
    subst u
    have hyv : y = v := Subtype.ext (Subtype.ext (congrArg Prod.snd he))
    subst v
    rfl
  let : Finite (Subgroup A) := Finite.of_injective (fun K : Subgroup A => (K : Set A)) SetLike.coe_injective
  let : Fintype S := Fintype.ofFinite S
  let (H : S) : Fintype (X H) := Fintype.ofFinite (X H)
  have hX (H : S) : Nat.card (X H) = 8 := by
    have hh := Set.ncard_add_ncard_compl ({1} : Set H.val)
    rw [Set.ncard_singleton] at hh
    change 1 + Nat.card (X H) = Nat.card H.val at hh
    have := H.property
    omega
  have hXY (H : S) : 48 ≤ Nat.card (Σ x : X H, Y H x) := by
    rw [Nat.card_sigma]
    have hh : ∑ _x : X H, 6 ≤ ∑ x : X H, Nat.card (Y H x) :=
      sum_le_sum (fun x _ => card_nine_generating_seconds H.property x.val x.property)
    simpa [← Nat.card_eq_fintype_card, hX H] using hh
  have all : ∑ _H : S, 48 ≤ ∑ H : S, Nat.card (Σ x : X H, Y H x) :=
    sum_le_sum (fun H _ => hXY H)
  have cap := Nat.card_le_card_of_injective encode hinj
  rw [Nat.card_sigma, Nat.card_prod, hA] at cap
  simp only [sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id, ← Nat.card_eq_fintype_card] at all
  change Nat.card S ≤ 136
  omega

end Erdos1160

/-- info: 'Erdos1160.card_order_nine_subgroups_of_order_eighty_one_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_order_nine_subgroups_of_order_eighty_one_le
