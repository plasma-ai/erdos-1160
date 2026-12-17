module

public import Erdos1160.OddTwentyOneCoreQuotientCover
public import Erdos1160.OddTwentyOneOrder1344FullBudget
public import Erdos1160.OddTwentyOneOrder1344FullCount

import Mathlib.Tactic.Ring

/-!
# The effective odd-part-twenty-one count through order-1344 quotients
-/

@[expose] public section

open Finset

namespace Erdos1160

local instance oddTwentyOneThrough1344TailPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance oddTwentyOneThrough1344TailPrimeSeven : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

/-- The binary core quotient has order 1344 and sixty-four Sylow seven
subgroups. -/
def HasOddTwentyOneOrder1344CoreQuotient (E : FiniteGrp.{0}) : Prop :=
  ∃ P : Sylow 2 E, Nat.card (E ⧸ P.normalCore) = 1344 ∧
    Nat.card (Sylow 7 (E ⧸ P.normalCore)) = 64

private theorem order1344_core_quotient_family_of_card
    {E : FiniteGrp.{0}} {a : ℕ} (hE : Nat.card E = 2 ^ a * 21)
    (h : HasOddTwentyOneOrder1344CoreQuotient E) :
    6 ≤ a ∧ OddTwentyOneOrder1344Family (a - 6) 2 E := by
  obtain ⟨P, hQ, h64⟩ := h
  obtain ⟨r, hr⟩ := (P.isPGroup'.to_le P.normalCore_le).exists_card_eq
  have hQ' : Nat.card (E ⧸ P.normalCore) = 2 ^ 6 * 21 := hQ
  have hsum : r + 6 = a := by
    have hprod := P.normalCore.card_mul_index
    rw [hr, P.normalCore.index_eq_card, hQ', ← mul_assoc, ← pow_add, hE] at hprod
    exact Nat.pow_right_injective (by decide)
      (Nat.eq_of_mul_eq_mul_right (by decide) hprod)
  exact ⟨by omega, (show a - 6 = r by omega) ▸
    oddTwentyOneOrder1344Family_two_of_sylow_core P hr hQ h64⟩

/-- All binary extensions with an order-1344 core quotient and sixty-four
Sylow seven subgroups fit the per-order allowance. -/
theorem mul_odd_twenty_one_order1344_core_quotient_count_le
    {M C a m L : ℕ} (hpower : PowerUpperBound M C) (hm : 256 ≤ m) (hM : 10 * M ≤ 7 * m)
    (hbudget : L * C ≤ 2 ^ m) (hn : 2 ^ a * 21 < 2 ^ m) :
    L * 2 ^ m * gWith HasOddTwentyOneOrder1344CoreQuotient (2 ^ a * 21) ≤ g (2 ^ m) := by
  by_cases ha : 6 ≤ a
  · have heq : 2 ^ a * 21 = 2 ^ (a - 6) * 1344 := by
      rw [show (1344 : ℕ) = 2 ^ 6 * 21 from rfl, ← mul_assoc, ← pow_add, Nat.sub_add_cancel ha]
    have hsub : gWith HasOddTwentyOneOrder1344CoreQuotient (2 ^ a * 21) ≤
        gWith (OddTwentyOneOrder1344Family (a - 6) 2) (2 ^ a * 21) := by
      apply Set.ncard_le_ncard _ (classesWith_finite _ _)
      apply Set.image_mono
      rintro E ⟨hE, h⟩
      exact ⟨hE, (order1344_core_quotient_family_of_card hE h).2⟩
    apply (Nat.mul_le_mul_left _ hsub).trans
    rw [heq]
    exact mul_odd_twenty_one_order1344_full_count_le hpower hm hM hbudget (heq ▸ hn)
      (gWith_odd_twenty_one_order1344_family_full_le (a - 6))
  · have hz : classesWith HasOddTwentyOneOrder1344CoreQuotient (2 ^ a * 21) = ∅ := by
      ext x
      constructor
      · rintro ⟨E, ⟨hE, h⟩, _⟩
        exact (ha (order1344_core_quotient_family_of_card hE h).1).elim
      · simp
    have hcount : gWith HasOddTwentyOneOrder1344CoreQuotient (2 ^ a * 21) = 0 := by
      change (classesWith HasOddTwentyOneOrder1344CoreQuotient (2 ^ a * 21)).ncard = 0
      rw [hz, Set.ncard_empty]
    simp [hcount]

/-- The previous eight-Sylow-seven families and all order-1344
quotients with sixty-four Sylow seven subgroups share one allowance. -/
theorem mul_sum_odd_twenty_one_core_quotients_through_1344_le
    {M C m : ℕ} (hpower : PowerUpperBound M C) (hm : 256 ≤ m) (hM : 10 * M ≤ 7 * m)
    (hbudget : 64 * C ≤ 2 ^ m) :
    64 * (∑ n ∈ Ico 1 (2 ^ m) with oddPart n = 21,
      (gWith HasNonsolvableBinaryCoreQuotientWithEightSylowSeven n +
        gWith HasOddTwentyOneOrder1344CoreQuotient n)) ≤ g (2 ^ m) := by
  let O := (Ico 1 (2 ^ m)).filter fun n => oddPart n = 21
  have hord {n : ℕ} (hn : n ∈ O) : 2 ^ n.factorization 2 * 21 = n :=
    (mem_filter.mp hn).2 ▸ two_pow_mul_oddPart n
  have hcard : O.card ≤ m := calc
    _ ≤ (range m).card := by
      apply card_le_card_of_injOn (fun n => n.factorization 2)
      · intro n hn
        have hlt : n < 2 ^ m := (mem_Ico.mp (mem_filter.mp hn).1).2
        have hle : 2 ^ n.factorization 2 ≤ n := calc
          _ ≤ 2 ^ n.factorization 2 * 21 := Nat.le_mul_of_pos_right _ (by decide)
          _ = _ := hord hn
        exact mem_range.mpr ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hle.trans_lt hlt))
      · intro n hn k hk h
        exact (hord hn).symm.trans ((congrArg (fun u : ℕ => 2 ^ u * 21) h).trans (hord hk))
    _ = _ := card_range _
  have hroom : 4 * m ≤ 2 ^ m := calc
    _ ≤ 8 * (m - 3 + 1) := by omega
    _ ≤ 8 * 2 ^ (m - 3) := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt Nat.lt_two_pow_self)
    _ = _ := by
      rw [show (8 : ℕ) = 2 ^ 3 from rfl, mul_comm, ← pow_add, Nat.sub_add_cancel (by omega : 3 ≤ m)]
  have hbudget' : 32 * C ≤ 2 ^ m :=
    (Nat.mul_le_mul_right C (by decide : 32 ≤ 64)).trans hbudget
  apply Nat.le_of_mul_le_mul_left (c := 2 ^ m) _ (Nat.two_pow_pos m)
  calc
    _ = 4 * (∑ n ∈ O, 16 * 2 ^ m *
          (gWith HasNonsolvableBinaryCoreQuotientWithEightSylowSeven n +
            gWith HasOddTwentyOneOrder1344CoreQuotient n)) := by
      rw [← mul_sum]
      ring
    _ ≤ 4 * (∑ _n ∈ O, g (2 ^ m)) := by
      apply Nat.mul_le_mul_left
      apply sum_le_sum
      intro n hn
      have heq := hord hn
      have hlt : 2 ^ n.factorization 2 * 21 < 2 ^ m := heq.symm ▸ (mem_Ico.mp (mem_filter.mp hn).1).2
      have hA : 32 * 2 ^ m * gWith HasNonsolvableBinaryCoreQuotientWithEightSylowSeven n ≤
          g (2 ^ m) := heq ▸ mul_odd_twenty_one_eight_sylow_seven_core_count_le
            (L := 32) hpower hm hM hbudget hlt
      have hB : 32 * 2 ^ m * gWith HasOddTwentyOneOrder1344CoreQuotient n ≤
          g (2 ^ m) := heq ▸ mul_odd_twenty_one_order1344_core_quotient_count_le
            (L := 32) hpower hm hM hbudget' hlt
      have htwo (v : ℕ) : 32 * 2 ^ m * v = 2 * (16 * 2 ^ m * v) := by ring
      rw [htwo] at hA hB
      rw [Nat.mul_add]
      omega
    _ = (4 * O.card) * g (2 ^ m) := by simp [mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ hcard).trans hroom)

/-- Any nonsolvable group outside the counted families has binary core
quotient exponent between seven and eighteen. Its Sylow seven count is
`8 ^ j` with `2 ≤ j` and `3 * j ≤ u`. -/
theorem odd_twenty_one_residual_nonsolvable_core_quotient
    {E : FiniteGrp.{0}} {a : ℕ} (P : Sylow 2 E) (hE : Nat.card E = 2 ^ a * 21)
    (hNS : ¬ Group.IsSolvable E)
    (h8 : ¬ HasNonsolvableBinaryCoreQuotientWithEightSylowSeven E)
    (h1344 : ¬ HasOddTwentyOneOrder1344CoreQuotient E) :
    ∃ u j : ℕ, 7 ≤ u ∧ u ≤ 18 ∧ 2 ≤ j ∧ 3 * j ≤ u ∧
      Nat.card (E ⧸ P.normalCore) = 2 ^ u * 21 ∧
      Nat.card (Sylow 7 (E ⧸ P.normalCore)) = 8 ^ j := by
  obtain ⟨r, u, _, hu18, _, hQ, _⟩ := exists_odd_twenty_one_binary_core_quotient P hE
  have h64 := (odd_twenty_one_core_size_of_nonsolvable_uncovered P hE hNS h8).1
  obtain ⟨j, hju, hj⟩ := exists_sylow_seven_count_pow_eight_of_odd_twenty_one hQ
  have hj2 : 2 ≤ j := by
    by_contra! h
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> norm_num [hj] at h64
  have hu7 : 7 ≤ u := by
    by_contra! h
    have hu6 : u = 6 := by omega
    have hej : j = 2 := by omega
    have hQ6 : Nat.card (E ⧸ P.normalCore) = 2 ^ 6 * 21 := hu6 ▸ hQ
    have hj2eq : Nat.card (Sylow 7 (E ⧸ P.normalCore)) = 8 ^ 2 := hej ▸ hj
    exact h1344 ⟨P, hQ6, hj2eq⟩
  exact ⟨u, j, hu7, hu18, hj2, hju, hQ, hj⟩

end Erdos1160

/-- info: 'Erdos1160.mul_sum_odd_twenty_one_core_quotients_through_1344_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_sum_odd_twenty_one_core_quotients_through_1344_le

/-- info: 'Erdos1160.odd_twenty_one_residual_nonsolvable_core_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.odd_twenty_one_residual_nonsolvable_core_quotient
