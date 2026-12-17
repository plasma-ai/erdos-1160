module

public import Erdos1160.Classes
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.Sylow
import all Erdos1160.Order1260SimpleDivisors
import Erdos1160.Order792Sylow
import Erdos1160.SylowCore
import Mathlib.GroupTheory.Subgroup.Simple

/-!
# The simple order-2520 groups with an index-seven subgroup
-/

@[expose] public section

open Equiv Subgroup

namespace Erdos1160

/-- The full-order simple class still to be bounded after the alternating case. -/
def Order2520SimpleWithoutIndexSeven (G : FiniteGrp.{0}) : Prop :=
  IsSimpleGroup G ∧ ∀ H : Subgroup G, H.index ≠ 7

/-- In either remaining Sylow-seven action, the normalizer has index 36 or 120. -/
theorem order2520_simple_sylow_seven_cases {G : Type*} [Group G] [Finite G]
    [IsSimpleGroup G] (hNS : ¬ Group.IsSolvable G) (hG : Nat.card G = 2520) :
    Nat.card (Sylow 7 G) = 36 ∨ Nat.card (Sylow 7 G) = 120 := by
  classical
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let P : Sylow 7 G := default
  have hP (T : Sylow 7 G) : Nat.card T = 7 ∧ T.index = 360 :=
    sylow_card_index_of_card_eq_prime_pow_mul T (a := 1) (k := 360) hG (by decide)
  let N := normalizer (P : Set G)
  have hmul : Nat.card N * Nat.card (Sylow 7 G) = 2520 := by
    rw [P.card_eq_index_normalizer]
    exact N.card_mul_index.trans hG
  have hdiv : Nat.card (Sylow 7 G) ∣ 360 := (hP P).2 ▸ P.card_dvd_index
  have test : ∀ d ∈ (360 : ℕ).divisors, d ≡ 1 [MOD 7] →
      d = 1 ∨ d = 8 ∨ d = 15 ∨ d = 36 ∨ d = 120 := by decide +kernel
  rcases test _ (Nat.mem_divisors.mpr ⟨hdiv, by decide⟩) (card_sylow_modEq_one 7 G) with
    h | h | h | h | h
  · exact (false_of_unique_prime_sylow hNS P (hP P).1 h).elim
  · let X := Sylow 7 G
    let : Fintype X := Fintype.ofFinite X
    let f := MulAction.toPermHom G X
    have hf : Function.Injective f := simple_sylow_action_injective (fun T => (hP T).1)
      (by rw [h]; decide)
    let C := P.toSubgroup.map f
    have hC : Nat.card C = 7 := (card_map_of_injective hf).trans (hP P).1
    have hX : Fintype.card X = 8 := Nat.card_eq_fintype_card.symm.trans h
    have hN : Nat.card N ∣ 42 := by
      rw [← card_map_of_injective (K := N) hf]
      exact (card_dvd_of_le (le_normalizer_map f (H := P.toSubgroup))).trans
        (card_normalizer_prime_perm_succ_dvd Nat.prime_seven hX C hC)
    rw [h] at hmul
    exact ((by decide : ¬ 315 ∣ 42) ((show Nat.card N = 315 by omega) ▸ hN)).elim
  · let e : Sylow 7 G ≃ Fin 15 := (Finite.equivFin _).trans (finCongr h)
    have hN := normalizer_seven_dvd_of_faithful_even_fifteen_sylows
      (fun T => (hP T).1) e
      (simple_sylow_action_injective (fun T => (hP T).1) (by rw [h]; decide))
      (sign_eq_one_of_simple_of_two_lt_card (by rw [hG]; decide)
        (e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom G (Sylow 7 G)))) P
    change Nat.card N ∣ 294 at hN
    rw [h] at hmul
    exact ((by decide : ¬ 168 ∣ 294) ((show Nat.card N = 168 by omega) ▸ hN)).elim
  · exact Or.inl h
  · exact Or.inr h

/-- The faithful action on seven cosets realizes the alternating group on seven letters. -/
theorem order2520_alternating_of_simple_index_seven {G : Type*} [Group G] [Finite G]
    [IsSimpleGroup G] (hG : Nat.card G = 2520) (H : Subgroup G) (hH : H.index = 7) :
    Nonempty (G ≃* alternatingGroup (Fin 7)) := by
  have ht : H ≠ ⊤ := by rintro rfl; simp at hH
  have hcore := (IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore).resolve_right
    (fun h => ht (top_le_iff.mp (h ▸ H.normalCore_le)))
  let e : G ⧸ H ≃ Fin 7 := (Finite.equivFin _).trans (finCongr (H.index_eq_card.symm.trans hH))
  let f := e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom G (G ⧸ H))
  have hinj : Function.Injective (MulAction.toPermHom G (G ⧸ H)) :=
    (MonoidHom.ker_eq_bot_iff _).mp (H.normalCore_eq_ker.symm.trans hcore)
  let e' : G ≃* f.range := MonoidHom.ofInjective (e.permCongrHom.injective.comp hinj)
  have hcard : Nat.card f.range = 2520 := (Nat.card_congr e'.toEquiv).symm.trans hG
  have hindex : f.range.index = 2 := by
    rw [f.range.index_eq_card_div, hcard, Nat.card_perm, Nat.card_fin]
    decide +kernel
  exact ⟨e'.trans (MulEquiv.subgroupCongr (Perm.eq_alternatingGroup_of_index_eq_two hindex))⟩

/-- The simple cases with an index-seven subgroup contribute at most one class. -/
theorem gWith_order2520_simple_le_residual :
    gWith (fun G => IsSimpleGroup G) 2520 ≤
      1 + gWith Order2520SimpleWithoutIndexSeven 2520 := by
  classical
  let A := FiniteGrp.of (alternatingGroup (Fin 7))
  have hcover : classesWith (fun G => IsSimpleGroup G) 2520 ⊆
      {cls A} ∪ classesWith Order2520SimpleWithoutIndexSeven 2520 := by
    rintro _ ⟨G, ⟨hG, hs⟩, rfl⟩
    let : IsSimpleGroup G := hs
    by_cases h : ∃ H : Subgroup G, H.index = 7
    · obtain ⟨H, hH⟩ := h
      exact Or.inl (Set.mem_singleton_iff.mpr ((cls_eq_iff G A).mpr
        (order2520_alternating_of_simple_index_seven hG H hH)))
    · exact Or.inr ⟨G, ⟨hG, hs, fun H hH => h ⟨H, hH⟩⟩, rfl⟩
  have hn := Set.ncard_le_ncard hcover
    ((Set.finite_singleton _).union (classesWith_finite Order2520SimpleWithoutIndexSeven 2520))
  exact hn.trans ((Set.ncard_union_le _ _).trans_eq (by rw [Set.ncard_singleton, gWith]))

end Erdos1160
