module

public import Erdos1160.WeightedCosetCount
import Mathlib.GroupTheory.Perm.Centralizer

@[expose] public section

open Finset Equiv
open scoped Nat

namespace Erdos1160.WeightedCosets

variable (d : ℕ)

private abbrev CycleType (k : Fin (d/2+1)) :=
  {t : (Perm (Fin d)) // t.cycleType = Multiset.replicate k.val 2}

private theorem card_transposition_cycle_type (k : Fin (d/2+1)) :
    Nat.card (CycleType d k) = d ! / ((d - k.val * 2)! * 2 ^ k.val * k.val !) := by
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
  have hvalid : s.sum ≤ Fintype.card (Fin d) ∧ ∀ a ∈ s, 2 ≤ a := by
    constructor
    · rw [hs, Fintype.card_fin]
      have hk := k.isLt
      omega
    · intro a ha
      exact le_of_eq (Multiset.mem_replicate.mp ha).2.symm
  change Nat.card {t : (Perm (Fin d)) // t.cycleType = s} = _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Perm.card_of_cycleType,
    ite_eq_left hvalid, Fintype.card_fin, hs, hp, hcount]

theorem card_involution_le : Nat.card (Involutions d) ≤ ∑ k : Fin (d/2+1), d ! / ((d - k.val*2)! * 2^k.val * k.val !) := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let code (t : Involutions d) : Σ k : Fin (d/2+1), CycleType d k := by
    have he := Perm.cycleType_of_pow_prime_eq_one t.property
    have hsize := t.val.sum_cycleType_le
    rw [he, Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id, Fintype.card_fin] at hsize
    exact ⟨⟨t.val.cycleType.card, by omega⟩, t.val, he⟩
  have hinj : Function.Injective code := by
    intro s t h
    exact Subtype.ext (congrArg (fun c : Σ k : Fin (d/2+1), CycleType d k => c.2.val) h)
  calc
    _ ≤ Nat.card (Σ k : Fin (d/2+1), CycleType d k) := Nat.card_le_card_of_injective code hinj
    _ = ∑ k : Fin (d/2+1), Nat.card (CycleType d k) := Nat.card_sigma
    _ = ∑ k : Fin (d/2+1), d ! / ((d - k.val * 2)! * 2 ^ k.val * k.val !) := by
      exact sum_congr rfl fun k _ => card_transposition_cycle_type d k


end Erdos1160.WeightedCosets
