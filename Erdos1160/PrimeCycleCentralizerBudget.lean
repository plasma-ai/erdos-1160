module

public import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! # Centralizer sizes of prime-order permutations with few fixed points -/

@[expose] public section

open Equiv Subgroup

namespace Erdos1160

theorem nat_card_centralizer_of_prime_order {X : Type*} [Finite X]
    {p : ℕ} [Fact p.Prime] (s : Perm X) (hs : orderOf s = p) :
    ∃ k : ℕ, Nat.card (Function.fixedPoints s) + k * p = Nat.card X ∧
      Nat.card (centralizer ({s} : Set (Perm X))) =
        (Nat.card (Function.fixedPoints s)).factorial * p ^ k * k.factorial := by
  classical
  let : Fintype X := Fintype.ofFinite _
  let k := s.cycleType.card
  have ht : s.cycleType = Multiset.replicate k p :=
    Perm.cycleType_of_pow_prime_eq_one (hs ▸ pow_orderOf_eq_one s)
  have hsum : s.cycleType.sum = k * p := by rw [ht, Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id]
  have hf : Nat.card (Function.fixedPoints s) = Fintype.card X - s.cycleType.sum := by
    rw [Nat.card_eq_fintype_card, Perm.card_fixedPoints]
  have hk : k ≠ 0 := by
    intro he
    have he' : s.cycleType = 0 := by rw [ht, he]; rfl
    have hs1 : s = 1 := Perm.cycleType_eq_zero.mp he'
    rw [hs1, orderOf_one] at hs
    exact (Fact.out : p.Prime).ne_one hs.symm
  have hset : (Multiset.replicate k p).toFinset = {p} := by ext x; simp [hk]
  refine ⟨k, ?_, ?_⟩
  · rw [hf, ← hsum, Nat.sub_add_cancel s.sum_cycleType_le, Nat.card_eq_fintype_card]
  · rw [Perm.nat_card_centralizer, ← hf, ht, hset, Finset.prod_singleton, Multiset.prod_replicate,
      Multiset.count_replicate_self]

theorem order_three_centralizer_degree_fifty_six_le {X : Type*} [Finite X] (s : Perm X)
    (hs : orderOf s = 3) (hd : Nat.card X ≤ 56) (hf : Nat.card (Function.fixedPoints s) ≤ 8) :
    Nat.card (centralizer ({s} : Set (Perm X))) ≤ 36314510353646404239360000 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨k,h,he⟩ := nat_card_centralizer_of_prime_order s hs
  have hk : k < 19 := by omega
  have ht : ∀ f ∈ Finset.range 9, ∀ k ∈ Finset.range 19, f + k * 3 ≤ 56 →
      f.factorial * 3 ^ k * k.factorial ≤ 36314510353646404239360000 := by decide +kernel
  rw [he]
  exact ht _ (Finset.mem_range.mpr (by omega)) _ (Finset.mem_range.mpr hk) (h.trans_le hd)

end Erdos1160
