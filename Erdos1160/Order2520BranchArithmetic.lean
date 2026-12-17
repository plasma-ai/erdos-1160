module

public import Mathlib.GroupTheory.Perm.Centralizer
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod

/-!
# Separate numerical caps in the 120-Sylow-seven branch
-/

@[expose] public section

namespace Erdos1160

open Equiv Finset

/-- Each involution on fifteen letters is labeled by the number of transpositions
in its cycle type. -/
theorem order2520_card_involutions_fifteen :
    Nat.card {t : Perm (Fin 15) // t ^ 2 = 1} ≤ 10349536 := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let T := {t : Perm (Fin 15) // t ^ 2 = 1}
  let C (k : Fin 8) := {t : Perm (Fin 15) // t.cycleType = Multiset.replicate k.val 2}
  let code (t : T) : Σ k : Fin 8, C k := by
    have he := Perm.cycleType_of_pow_prime_eq_one t.property
    have hs := t.val.sum_cycleType_le
    rw [he, Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id, Fintype.card_fin] at hs
    exact ⟨⟨t.val.cycleType.card, by omega⟩, t.val, he⟩
  have hi : Function.Injective code := fun _ _ h =>
    Subtype.ext (congrArg (fun c : Σ k : Fin 8, C k => c.2.val) h)
  have hc (k : Fin 8) : Nat.card (C k) =
      (15 : ℕ).factorial / ((15 - k.val * 2).factorial * 2^k.val * k.val.factorial) := by
    let s := Multiset.replicate k.val 2
    have hs : s.sum = k.val * 2 := by simp [s, Multiset.sum_replicate]
    have hp : s.prod = 2^k.val := Multiset.prod_replicate _ _
    have hn : (∏ a ∈ s.toFinset, (s.count a).factorial) = k.val.factorial := by
      by_cases h : k.val = 0
      · simp [s, h]
      · have he : s.toFinset = {2} := by ext x; simp [s, h]
        rw [he, prod_singleton, Multiset.count_replicate_self]
    have good : s.sum ≤ Fintype.card (Fin 15) ∧ ∀ a ∈ s, 2 ≤ a := by
      refine ⟨by rw [hs, Fintype.card_fin]; have := k.isLt; omega, fun a ha => ?_⟩
      exact (Multiset.mem_replicate.mp ha).2.symm.le
    change Nat.card {t : Perm (Fin 15) // t.cycleType = s} = _
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Perm.card_of_cycleType,
      ite_eq_left good, Fintype.card_fin, hs, hp, hn]
  have ht := Nat.card_le_card_of_injective code hi
  rw [Nat.card_sigma] at ht
  exact ht.trans_eq ((sum_congr rfl (fun k _ => hc k)).trans (by decide +kernel))

/-- Orbit multiplicities for a degree-15 set of a group of order 21. The coordinates
are the multiplicities of the transitive sets of sizes one, three and seven. -/
def order2520FifteenPatterns : Finset (Fin 16 × Fin 6 × Fin 3) :=
  Finset.univ.filter fun p => p.1.val + 3*p.2.1.val + 7*p.2.2.val = 15

theorem order2520_card_fifteen_patterns : order2520FifteenPatterns.card = 10 := by decide +kernel

theorem order2520_overgroup_fifteen_cap :
    10 * 10349536 ^ 2 = 1071128954152960 := by decide

theorem order2520_maximal_seven_small_five_cap :
    2 * 119952692896 = 239905385792 := by decide

theorem order2520_maximal_seven_large_five_cap :
    2 * (2 ^ 10 * 29 ^ 3) * (35 * 24 * 2 ^ 30) = 45050861670912491520 := by decide

theorem order2520_no_index_seven_120_branch_arithmetic :
    1071128954152960 + 239905385792 + 45050861670912491520 = 45051933039772030272 := by decide

end Erdos1160
