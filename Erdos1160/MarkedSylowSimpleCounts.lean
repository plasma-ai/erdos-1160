module

public import Erdos1160.SharedSylowPermutationDegree
import Mathlib.GroupTheory.Perm.Centralizer

@[expose] public section

open Finset Equiv Subgroup

namespace Erdos1160.SeedThirteen

/-- In degree below three times the prime, a nontrivial element of prime order has one or two cycles. -/
theorem card_prime_order_permutations_le_two_types {p d : ℕ} (hp : p.Prime) (hd : d < 3 * p) :
    Nat.card {z : Perm (Fin d) // orderOf z = p} ≤
      ({z : Perm (Fin d) | z.cycleType = Multiset.replicate 1 p} : Finset _).card +
      ({z : Perm (Fin d) | z.cycleType = Multiset.replicate 2 p} : Finset _).card := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let A (k : ℕ) : Finset (Perm (Fin d)) := {z | z.cycleType = Multiset.replicate k p}
  let X := {z : Perm (Fin d) // orderOf z = p}
  have hm (z : X) : z.val ∈ A 1 ∪ A 2 := by
    let g := z.val
    have hpow : g ^ p = 1 := z.property ▸ pow_orderOf_eq_one g
    have htype := Perm.cycleType_of_pow_prime_eq_one hpow
    have hs := g.sum_cycleType_le
    rw [htype, Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id, Fintype.card_fin] at hs
    have hne : g ≠ 1 := by
      intro he
      have h : orderOf g = p := z.property
      rw [he, orderOf_one] at h
      exact hp.ne_one h.symm
    have hpos := Perm.card_cycleType_pos.mpr hne
    have hle : g.cycleType.card < 3 := by
      exact (Nat.mul_lt_mul_right hp.pos).mp (hs.trans_lt hd)
    rcases (by omega : g.cycleType.card = 1 ∨ g.cycleType.card = 2) with he | he
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨mem_univ _, by simpa only [he] using htype⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨mem_univ _, by simpa only [he] using htype⟩)
  let f (z : X) : ↥(A 1 ∪ A 2) := ⟨z.val, hm z⟩
  have hi : Function.Injective f := fun _ _ h => Subtype.ext (congrArg (fun y : ↥(A 1 ∪ A 2) => y.val) h)
  have h := Nat.card_le_card_of_injective f hi
  rw [Nat.card_eq_fintype_card (α := ↥(A 1 ∪ A 2)), Fintype.card_coe] at h
  exact h.trans (Finset.card_union_le _ _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem gWith_order5600_simple_le : gWith (fun G => IsSimpleGroup G) 5600 ≤ 795745067024793600 := by
  have hperm : Nat.card {z : Perm (Fin 14) // orderOf z = 7} ≤ 892045440 := by
    have h := card_prime_order_permutations_le_two_types (by decide : Nat.Prime 7) (by decide : 14 < 3 * 7)
    rw [Perm.card_of_cycleType, Perm.card_of_cycleType, Fintype.card_fin] at h
    exact h.trans (by decide +kernel)
  apply (gWith_simple_le_marked_sylow_two_generators (A := Perm (Fin 14)) (p := 5) (q := 7) (u := 25)
    (by decide) (by decide) (by decide) ?_ ?_ ?_ (fun G hi hG => @exists_faithful_action_of_simple_order5600 G hi hG)).trans
  · exact (Nat.pow_le_pow_left hperm 2).trans_eq (by decide)
  · intro G hG P
    let : Fact (Nat.Prime 5) := ⟨by decide⟩
    exact (sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 224) hG (by decide)).1
  · rw [Nat.card_perm, Nat.card_fin]
    decide +kernel
  · rw [← socleFactoredDivisors_eq]
    decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem gWith_order5880_simple_le : gWith (fun G => IsSimpleGroup G) 5880 ≤ 178175756705300640000 := by
  have hperm : Nat.card {z : Perm (Fin 15) // orderOf z = 7} ≤ 13348249200 := by
    have h := card_prime_order_permutations_le_two_types (by decide : Nat.Prime 7) (by decide : 15 < 3 * 7)
    rw [Perm.card_of_cycleType, Perm.card_of_cycleType, Fintype.card_fin] at h
    exact h.trans (by decide +kernel)
  apply (gWith_simple_le_marked_sylow_two_generators (A := Perm (Fin 15)) (p := 7) (q := 7) (u := 49)
    (by decide) (by decide) (by decide) ?_ ?_ ?_ (fun G hi hG => @exists_faithful_action_of_simple_order5880 G hi hG)).trans
  · exact (Nat.pow_le_pow_left hperm 2).trans_eq (by decide)
  · intro G hG P
    let : Fact (Nat.Prime 7) := ⟨by decide⟩
    exact (sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 120) hG (by decide)).1
  · rw [Nat.card_perm, Nat.card_fin]
    decide +kernel
  · rw [← socleFactoredDivisors_eq]
    decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem gWith_order7056_simple_le : gWith (fun G => IsSimpleGroup G) 7056 ≤ 7409940437251200452198400 := by
  have hperm : Nat.card {z : Perm (Fin 18) // orderOf z = 7} ≤ 2722120577280 := by
    have h := card_prime_order_permutations_le_two_types (by decide : Nat.Prime 7) (by decide : 18 < 3 * 7)
    rw [Perm.card_of_cycleType, Perm.card_of_cycleType, Fintype.card_fin] at h
    exact h.trans (by decide +kernel)
  apply (gWith_simple_le_marked_sylow_two_generators (A := Perm (Fin 18)) (p := 7) (q := 7) (u := 49)
    (by decide) (by decide) (by decide) ?_ ?_ ?_ (fun G hi hG => @exists_faithful_action_of_simple_order7056 G hi hG)).trans
  · exact (Nat.pow_le_pow_left hperm 2).trans_eq (by decide)
  · intro G hG P
    let : Fact (Nat.Prime 7) := ⟨by decide⟩
    exact (sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 144) hG (by decide)).1
  · rw [Nat.card_perm, Nat.card_fin]
    decide +kernel
  · rw [← socleFactoredDivisors_eq]
    decide +kernel

end Erdos1160.SeedThirteen
