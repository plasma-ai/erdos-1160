module

public import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.GroupTheory.Perm.Cycle.Type

@[expose] public section

open Finset Equiv

namespace Erdos1160

/-- A permutation of order p is counted by its number of disjoint p-cycles. -/
theorem card_prime_order_permutations_le_type_sum {d p : ℕ} (hp : p.Prime) :
    Nat.card {z : Perm (Fin d) // orderOf z = p} ≤
      ∑ k ∈ Finset.Icc 1 (d / p),
        ({z : Perm (Fin d) | z.cycleType = Multiset.replicate k p} : Finset _).card := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let A (k : ℕ) : Finset (Perm (Fin d)) := {z | z.cycleType = Multiset.replicate k p}
  let X := {z : Perm (Fin d) // orderOf z = p}
  let K := Finset.Icc 1 (d / p)
  have hm (z : X) : z.val ∈ K.biUnion A := by
    let g := z.val
    have htype := Perm.cycleType_of_pow_prime_eq_one (show g ^ p = 1 from z.property ▸ pow_orderOf_eq_one g)
    have hs := g.sum_cycleType_le
    rw [htype, Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id, Fintype.card_fin] at hs
    have hne : g ≠ 1 := by
      intro he
      have h : orderOf g = p := z.property
      rw [he, orderOf_one] at h
      exact hp.ne_one h.symm
    exact mem_biUnion.mpr ⟨g.cycleType.card, mem_Icc.mpr ⟨Perm.card_cycleType_pos.mpr hne,
      (Nat.le_div_iff_mul_le hp.pos).mpr hs⟩, mem_filter.mpr ⟨mem_univ _, htype⟩⟩
  let f (z : X) : ↥(K.biUnion A) := ⟨z.val, hm z⟩
  have hi : Function.Injective f := fun _ _ h => Subtype.ext (congrArg (fun y : ↥(K.biUnion A) => y.val) h)
  have h := Nat.card_le_card_of_injective f hi
  rw [Nat.card_eq_fintype_card (α := ↥(K.biUnion A)), Fintype.card_coe] at h
  exact h.trans (Finset.card_biUnion_le)

end Erdos1160
