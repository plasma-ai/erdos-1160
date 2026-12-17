module

public import Erdos1160.Order2520SmallerMoverCount
import Mathlib.GroupTheory.Perm.Centralizer

/-!
# Involutions on 28 points
-/

@[expose] public section

open Finset Equiv
open scoped Nat

namespace Erdos1160.Order4032

abbrev Ambient := Perm (Fin 28)
abbrev Involution := {t : Ambient // t ^ 2 = 1}
private abbrev CycleType (k : Fin 15) :=
  {t : Ambient // t.cycleType = Multiset.replicate k.val 2}

private theorem card_transposition_cycle_type (k : Fin 15) :
    Nat.card (CycleType k) = 28! / ((28 - k.val * 2)! * 2 ^ k.val * k.val !) := by
  classical
  let s := Multiset.replicate k.val 2
  have hs : s.sum = k.val * 2 := by
    simp [s, Multiset.sum_replicate]
  have hp : s.prod = 2 ^ k.val := Multiset.prod_replicate _ _
  have hcount : (∏ n ∈ s.toFinset, (s.count n)!) = k.val ! := by
    by_cases hk : k.val = 0
    · simp [s, hk]
    · have hf : s.toFinset = {2} := by
        ext n
        simp [s, hk]
      rw [hf, prod_singleton]
      rw [Multiset.count_replicate_self]
  have hvalid : s.sum ≤ Fintype.card (Fin 28) ∧ ∀ a ∈ s, 2 ≤ a := by
    constructor
    · rw [hs, Fintype.card_fin]
      have hk := k.isLt
      omega
    · intro a ha
      exact le_of_eq (Multiset.mem_replicate.mp ha).2.symm
  change Nat.card {t : Ambient // t.cycleType = s} = _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Perm.card_of_cycleType,
    ite_eq_left hvalid, Fintype.card_fin, hs, hp, hcount]

theorem card_involution_le : Nat.card Involution ≤ 17411277367391104 := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let code (t : Involution) : Σ k : Fin 15, CycleType k := by
    have he := Perm.cycleType_of_pow_prime_eq_one t.property
    have hsize := t.val.sum_cycleType_le
    rw [he, Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id, Fintype.card_fin] at hsize
    exact ⟨⟨t.val.cycleType.card, by omega⟩, t.val, he⟩
  have hinj : Function.Injective code := by
    intro s t h
    exact Subtype.ext (congrArg (fun c : Σ k : Fin 15, CycleType k => c.2.val) h)
  calc
    _ ≤ Nat.card (Σ k : Fin 15, CycleType k) := Nat.card_le_card_of_injective code hinj
    _ = ∑ k : Fin 15, Nat.card (CycleType k) := Nat.card_sigma
    _ = ∑ k : Fin 15, 28! / ((28 - k.val * 2)! * 2 ^ k.val * k.val !) := by
      exact sum_congr rfl fun k _ => card_transposition_cycle_type k
    _ = 17411277367391104 := by decide +kernel

end Erdos1160.Order4032
