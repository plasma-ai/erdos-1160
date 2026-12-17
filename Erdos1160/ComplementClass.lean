module

public import Erdos1160.PrimeCentralizerComplement

/-!
# Sylow normalizers in involution centralizers

If an involution centralizes a Sylow subgroup, its centralizer
contains the same Sylow subgroup. The local normalizer contains
the involution and its index is one modulo the prime.
-/

@[expose] public section

open Subgroup

namespace Erdos1160.CharacterRows

def classCompatible (p c C : ℕ) : Prop :=
  ∃ a ∈ C.divisors, 2 ∣ a ∧ a ∣ p * c * (p - 1) ∧ C / a % p = 1

instance (p c C : ℕ) : Decidable (classCompatible p c C) := by
  unfold classCompatible
  infer_instance

theorem classCompatible_of_centralizes {G : Type} [Group G] [Finite G] {p c : ℕ}
    [Fact p.Prime] (P : Sylow p G) (y : G) (hy : orderOf y = 2)
    (h : y ∈ centralizer (P : Set G))
    (hN : Nat.card (normalizer (P : Set G)) = p * c * (p - 1)) :
    classCompatible p c (Nat.card (centralizer ({y} : Set G))) := by
  let C := centralizer ({y} : Set G)
  have hle : P.toSubgroup ≤ C := fun x hx =>
    mem_centralizer_singleton_iff.mpr (mem_centralizer_iff.mp h x hx)
  let Q := P.subtype hle
  let N := normalizer (Q : Set C)
  have hmap : Q.toSubgroup.map C.subtype = P.toSubgroup := by
    rw [show Q.toSubgroup = P.toSubgroup.subgroupOf C from Sylow.coe_subtype P hle,
      map_subgroupOf_eq_of_le hle]
  refine ⟨Nat.card N, Nat.mem_divisors.mpr ⟨card_subgroup_dvd_card N, Nat.card_pos.ne'⟩,
    ?_, ?_, ?_⟩
  · let t : C := ⟨y, mem_centralizer_singleton_iff.mpr rfl⟩
    have ht : t ∈ N := by
      apply centralizer_le_normalizer
      intro x _
      exact Subtype.ext (mem_centralizer_singleton_iff.mp x.property)
    rw [← hy, ← show orderOf t = orderOf y from (Subgroup.orderOf_coe t).symm]
    exact N.orderOf_dvd_natCard ht
  · have hm : Nat.card (N.map C.subtype) = Nat.card N := card_map_of_injective C.subtype_injective
    rw [← hN, ← hm]
    apply card_dvd_of_le
    have he := le_normalizer_map (H := Q.toSubgroup) C.subtype
    rw [hmap] at he
    exact he
  · change Nat.card C / Nat.card N % p = 1
    rw [← N.card_mul_index, Nat.mul_div_cancel_left _ Nat.card_pos]
    have he := card_sylow_modEq_one p C
    rw [Q.card_eq_index_normalizer, Nat.ModEq, Nat.mod_eq_of_lt (Fact.out : p.Prime).one_lt] at he
    exact he

end Erdos1160.CharacterRows
