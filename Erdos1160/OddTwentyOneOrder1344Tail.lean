module

public import Erdos1160.OddParts
public import Erdos1160.OddTwentyOneOrder1344Count
public import Erdos1160.OddTwentyOneOrder1344RobustBudget

import Erdos1160.SolvableOddCoreQuotient
import Mathlib.Tactic.Ring

/-!
# The counted order-1344 quotient classes in the large odd-part tail
-/

@[expose] public section

open Finset

namespace Erdos1160

local instance oddTwentyOneOrder1344TailPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance oddTwentyOneOrder1344TailPrimeSeven : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

/-- The single-generator count handles the last four admissible core
exponents. The two-generator count applies to all remaining exponents. -/
def CountedOddTwentyOneOrder1344At (m a : ℕ) (E : FiniteGrp.{0}) : Prop :=
  6 ≤ a ∧
    if a - 6 + 15 ≤ m then OddTwentyOneOrder1344Family (a - 6) 2 E
    else OddTwentyOneOrder1344Family (a - 6) 1 E

/-- The selected order-1344 quotient classes fit the existing per-order
allowance at every exponent from 256. -/
theorem mul_counted_odd_twenty_one_order1344_at_le
    {M C a m L : ℕ} (hpower : PowerUpperBound M C) (hm : 256 ≤ m) (hM : 10 * M ≤ 7 * m)
    (hbudget : L * C ≤ 2 ^ m) (hn : 2 ^ a * 21 < 2 ^ m) :
    L * 2 ^ m * gWith (CountedOddTwentyOneOrder1344At m a) (2 ^ a * 21) ≤ g (2 ^ m) := by
  by_cases ha : 6 ≤ a
  · have heq : 2 ^ a * 21 = 2 ^ (a - 6) * 1344 := by
      rw [show (1344 : ℕ) = 2 ^ 6 * 21 from rfl, ← mul_assoc, ← pow_add, Nat.sub_add_cancel ha]
    by_cases hs : a - 6 + 15 ≤ m
    · have hP : CountedOddTwentyOneOrder1344At m a = OddTwentyOneOrder1344Family (a - 6) 2 := by
        funext E
        simp [CountedOddTwentyOneOrder1344At, ha, hs]
      rw [hP, heq]
      apply mul_odd_twenty_one_order1344_two_generator_count_le (r := a - 6) hpower hm hM hbudget hs
      rw [Nat.mul_assoc 2 (a - 6) (a - 6)]
      exact gWith_odd_twenty_one_order1344_family_le (a - 6) 2
    · have hP : CountedOddTwentyOneOrder1344At m a = OddTwentyOneOrder1344Family (a - 6) 1 := by
        funext E
        simp [CountedOddTwentyOneOrder1344At, ha, hs]
      rw [hP, heq]
      apply mul_odd_twenty_one_order1344_one_generator_count_le (r := a - 6) hpower hm hM hbudget (heq ▸ hn)
      simpa only [one_mul] using gWith_odd_twenty_one_order1344_family_le (a - 6) 1
  · have hzero : classesWith (CountedOddTwentyOneOrder1344At m a) (2 ^ a * 21) = ∅ := by
      ext x
      constructor
      · rintro ⟨E, ⟨_, hE⟩, _⟩
        exact (ha hE.1).elim
      · simp
    have hcount : gWith (CountedOddTwentyOneOrder1344At m a) (2 ^ a * 21) = 0 := by
      change (classesWith (CountedOddTwentyOneOrder1344At m a) (2 ^ a * 21)).ncard = 0
      rw [hzero, Set.ncard_empty]
    simp [hcount]

/-- The selected order-1344 quotient classes fit the same weighted sum
allowance as the previous large odd-part counts. -/
theorem mul_sum_counted_odd_twenty_one_order1344_at_le
    {M C m : ℕ} (hpower : PowerUpperBound M C) (hm : 256 ≤ m) (hM : 10 * M ≤ 7 * m)
    (hbudget : 64 * C ≤ 2 ^ m) :
    64 * (∑ n ∈ Ico 1 (2 ^ m) with oddPart n = 21,
      gWith (CountedOddTwentyOneOrder1344At m (n.factorization 2)) n) ≤ g (2 ^ m) := by
  let O := (Ico 1 (2 ^ m)).filter fun n => oddPart n = 21
  have hcard : O.card ≤ 2 ^ m :=
    (card_filter_le _ _).trans (by rw [Nat.card_Ico]; exact Nat.sub_le _ _)
  apply Nat.le_of_mul_le_mul_left (c := 2 ^ m) _ (Nat.two_pow_pos m)
  calc
    _ = ∑ n ∈ O, 64 * 2 ^ m * gWith (CountedOddTwentyOneOrder1344At m (n.factorization 2)) n := by
      rw [← mul_sum]
      ring
    _ ≤ ∑ _n ∈ O, g (2 ^ m) := by
      apply sum_le_sum
      intro n hn
      obtain ⟨hi, ho⟩ := mem_filter.mp hn
      have heq : 2 ^ n.factorization 2 * 21 = n := ho ▸ two_pow_mul_oddPart n
      have hlt : n < 2 ^ m := (mem_Ico.mp hi).2
      let a := n.factorization 2
      change 64 * 2 ^ m * gWith (CountedOddTwentyOneOrder1344At m a) n ≤ g (2 ^ m)
      exact heq ▸ mul_counted_odd_twenty_one_order1344_at_le hpower hm hM hbudget (heq.symm ▸ hlt)
    _ = O.card * g (2 ^ m) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hcard

/-- At order 1344 every quotient with sixty-four Sylow seven subgroups
is counted when the binary core exponent leaves a gap of fifteen. At a
smaller gap a generating pair consisting of the normalizer and one
element suffices. -/
theorem counted_odd_twenty_one_order1344_at_of_sylow_core
    {E : FiniteGrp.{0}} {m a r : ℕ} (P : Sylow 2 E)
    (hE : Nat.card E = 2 ^ a * 21) (hker : Nat.card P.normalCore = 2 ^ r)
    (hQ : Nat.card (E ⧸ P.normalCore) = 1344)
    (h64 : Nat.card (Sylow 7 (E ⧸ P.normalCore)) = 64)
    (h : r + 15 ≤ m ∨ ∃ (R : Sylow 7 (E ⧸ P.normalCore)) (t : E ⧸ P.normalCore),
      Subgroup.closure ((Subgroup.normalizer (R : Set (E ⧸ P.normalCore)) :
        Set (E ⧸ P.normalCore)) ∪ {t}) = ⊤) :
    CountedOddTwentyOneOrder1344At m a E := by
  let Q := E ⧸ P.normalCore
  have hQ' : Nat.card Q = 2 ^ 6 * 21 := hQ
  have hsum : r + 6 = a := by
    have hprod := P.normalCore.card_mul_index
    rw [hker, P.normalCore.index_eq_card, hQ', ← mul_assoc, ← pow_add, hE] at hprod
    exact Nat.pow_right_injective (by decide)
      (Nat.eq_of_mul_eq_mul_right (by decide) hprod)
  have hr : a - 6 = r := by omega
  refine ⟨by omega, ?_⟩
  rw [hr]
  split
  · exact oddTwentyOneOrder1344Family_two_of_sylow_core P hker hQ h64
  · rename_i hs
    obtain ⟨R, t, ht⟩ := h.resolve_left hs
    have hcore : ∀ N : Subgroup Q, N.Normal → IsPGroup 2 N → N = ⊥ :=
      fun N hN hP => @normal_pgroup_eq_bot_sylowCore_quotient E _ 2 _ P N hN hP
    let q : Fin 1 → Q := fun _ => t
    have hrange : Set.range q = {t} := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        rfl
      · rintro rfl
        exact ⟨0, rfl⟩
    refine ⟨FiniteGrp.of Q, hQ, ⟨h64, hcore, R, q, hrange.symm ▸ ht⟩, ?_⟩
    exact hker ▸ extensionOfKernelOrder_of_quotient P.normalCore (MulEquiv.refl Q)

end Erdos1160

/-- info: 'Erdos1160.mul_sum_counted_odd_twenty_one_order1344_at_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_sum_counted_odd_twenty_one_order1344_at_le

/-- info: 'Erdos1160.counted_odd_twenty_one_order1344_at_of_sylow_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.counted_odd_twenty_one_order1344_at_of_sylow_core
