module

public import Mathlib.GroupTheory.Index
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
meta import Lean.Elab.Tactic.Omega

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup
open scoped BigOperators

variable {G : Type*} [Group G] [Finite G]

private abbrev ExtendingTuples (H : Subgroup G) (l : ℕ) :=
  {x : Fin l → G // H ⊔ closure (Set.range x) = ⊤}

private abbrev NextGenerator (H : Subgroup G) := {x : G // H = ⊤ ∨ x ∉ H}

private theorem card_nextGenerator_ge_half (H : Subgroup G) : Nat.card G / 2 ≤ Nat.card (NextGenerator H) := by
  classical
  by_cases h : H = ⊤
  · let f (x : G) : NextGenerator H := ⟨x, Or.inl h⟩
    exact (Nat.div_le_self _ _).trans (Nat.card_le_card_of_injective f (fun _ _ he => congrArg Subtype.val he))
  · let C := ((H : Set G)ᶜ : Set G)
    let f (x : C) : NextGenerator H := ⟨x.val, Or.inr x.property⟩
    have hc : Nat.card C = Nat.card G - Nat.card H := by
      let _ := Fintype.ofFinite G
      rw [Nat.card_eq_fintype_card, Fintype.card_compl_set, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
      rfl
    have hd : 2 * Nat.card H ≤ Nat.card G := (Nat.mul_le_mul_right _ (one_lt_index_of_ne_top h)).trans_eq H.index_mul_card
    have hhalf : Nat.card G / 2 ≤ Nat.card C := by omega
    exact hhalf.trans (Nat.card_le_card_of_injective f (fun _ _ he => Subtype.ext (congrArg (fun a : NextGenerator H => a.val) he)))

/-- While a generated subgroup is proper, at least half the group extends it. Each such step at least halves its index. -/
private theorem card_extendingTuples_ge (l : ℕ) (H : Subgroup G) (hi : H.index ≤ 2 ^ l) :
    (Nat.card G / 2) ^ l ≤ Nat.card (ExtendingTuples H l) := by
  classical
  induction l generalizing H with
  | zero =>
    have hi' : H.index ≤ 1 := by simpa only [pow_zero] using hi
    have hpos := H.index_ne_zero_of_finite
    have hH : H = ⊤ := index_eq_one.mp (by omega)
    have : Nonempty (ExtendingTuples H 0) := ⟨⟨fun _ => 1, by simp [hH]⟩⟩
    rw [pow_zero]
    exact Nat.one_le_iff_ne_zero.mpr (Nat.card_pos_iff.mpr ⟨this, inferInstance⟩).ne'
  | succ l ih =>
    let K (a : NextGenerator H) := H ⊔ closure {a.val}
    have hindex (a : NextGenerator H) : (K a).index ≤ 2 ^ l := by
      rcases a.property with hH | ha
      · simp [K, hH, Nat.one_le_two_pow]
      · have hn : ¬K a ≤ H := fun hh => ha (hh ((le_sup_right : closure {a.val} ≤ K a) (subset_closure (Set.mem_singleton _))))
        have hrel : 2 ≤ H.relIndex (K a) := one_lt_index_of_ne_top (fun h => hn (subgroupOf_eq_top.mp h))
        have hmul : 2 * (K a).index ≤ 2 * 2 ^ l := calc
          _ ≤ H.relIndex (K a) * (K a).index := Nat.mul_le_mul_right _ hrel
          _ = H.index := relIndex_mul_index (show H ≤ K a from le_sup_left)
          _ ≤ _ := by simpa only [pow_succ'] using hi
        omega
    let D := (a : NextGenerator H) × ExtendingTuples (K a) l
    let prepend (d : D) : ExtendingTuples H (l + 1) :=
      ⟨Fin.cons d.1.val d.2.val, by
        rw [Fin.range_cons, ← Set.singleton_union, closure_union, ← sup_assoc]
        exact d.2.property⟩
    have hinj : Function.Injective prepend := by
      rintro ⟨a, v⟩ ⟨b, w⟩ he
      have hab : a = b := Subtype.ext (congrArg (fun x : ExtendingTuples H (l+1) => x.val 0) he)
      subst b
      have hvw : v = w := Subtype.ext (funext fun i => congrArg (fun x : ExtendingTuples H (l+1) => x.val i.succ) he)
      cases hvw
      rfl
    let _ := Fintype.ofFinite (NextGenerator H)
    calc
      _ = (Nat.card G / 2) * (Nat.card G / 2) ^ l := pow_succ' _ _
      _ ≤ Nat.card (NextGenerator H) * (Nat.card G / 2) ^ l := Nat.mul_le_mul_right _ (card_nextGenerator_ge_half H)
      _ = ∑ _ : NextGenerator H, (Nat.card G / 2) ^ l := by rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul, Nat.cast_id]
      _ ≤ ∑ a : NextGenerator H, Nat.card (ExtendingTuples (K a) l) := Finset.sum_le_sum fun a _ => ih _ (hindex a)
      _ = Nat.card D := Nat.card_sigma.symm
      _ ≤ _ := Nat.card_le_card_of_injective prepend hinj

/-- At least this many ordered b-tuples generate a group of order 2^b. -/
theorem card_simsGeneratingTuples_ge {b : ℕ} (hG : Nat.card G = 2 ^ b) :
    2 ^ ((b - 1) * b) ≤ Nat.card {v : Fin b → G // closure (Set.range v) = ⊤} := by
  have h := card_extendingTuples_ge b (⊥ : Subgroup G) (by rw [index_bot, hG])
  have he : 2 ^ ((b - 1) * b) = (2 ^ b / 2) ^ b := by
    cases b with
    | zero => simp
    | succ n => rw [Nat.succ_sub_one, pow_succ 2 n, Nat.mul_div_cancel _ (by decide : 0 < 2), pow_mul]
  simpa only [ExtendingTuples, bot_sup_eq, hG, ← he] using h

end Erdos1160.Higman
