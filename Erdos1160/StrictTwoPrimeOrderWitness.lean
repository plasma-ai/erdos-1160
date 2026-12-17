module

public import Erdos1160.StrictTwoPrimeFieldRemainder

import all Erdos1160.StrictFiniteFieldProjectiveRemainder
import all Erdos1160.StrictLargeOddPartAfterSmallPermutation
import all Erdos1160.StrictLargeOddPartAfterSmallPermutationAndTwentyOneAndBinaryHeavy
import all Erdos1160.StrictTwoPrimeFieldRemainder

public section

open Finset

namespace Erdos1160

/-- The strict order filter drops order 2496, whose odd part is 39, at every
endpoint. This witnesses a change of order filters. -/
theorem strictTwoPrimeOrderWitness {m : ℕ} (hm : 256 ≤ m) :
    2496 ∈ strictFieldProjectiveOrders m ∧ 2496 ∉ strictOrdersAfterTwoPrimeCatalogue m := by
  classical
  have hodd : oddPart 2496 = 39 := by decide +kernel
  have hno : ∀ {a n : ℕ}, PrimeCofactorChain a n → n = 2496 → False := by
    intro a n h he
    cases h with
    | twoPow =>
      have h := congrArg oddPart he
      simp [oddPart_two_pow, hodd] at h
    | @step p r hp _ hlt _ =>
      have hd : p ∣ 2496 := he ▸ dvd_mul_right p r
      have hf := (Nat.mem_primeFactors.mpr ⟨hp, hd, (by decide : 2496 ≠ 0)⟩)
      rw [show (2496 : ℕ).primeFactors = {2, 3, 13} by decide +kernel] at hf
      simp only [mem_insert, mem_singleton] at hf
      rcases hf with rfl | rfl | rfl <;> omega
  constructor
  · simp only [strictFieldProjectiveOrders, strictSmallPermutationOrders, mem_filter, mem_Ico]
    have hlt : 2496 < 2 ^ m := (show 2496 < 2 ^ 12 by decide).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))
    refine ⟨⟨⟨⟨by decide, hlt⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
    · rw [hodd]; decide
    · rintro ⟨a, ha⟩
      exact hno ha rfl
    · rintro ⟨hp, _⟩
      rw [hodd] at hp
      exact (by decide : ¬ Nat.Prime 39) hp
    · rintro ⟨p, _, hh⟩
      rw [hodd] at hh
      by_cases hp : p ≤ 6
      · have h := Nat.pow_le_pow_left hp 2
        omega
      · have h := Nat.pow_le_pow_left (show 7 ≤ p by omega) 2
        omega
    · rintro ⟨p, _, hp, hh⟩
      rw [hodd] at hh
      have h := Nat.pow_le_pow_left hp 3
      omega
    · rintro (h | h | ⟨p, _, hp, hh⟩)
      · omega
      · omega
      · rw [hodd] at hh
        have h := Nat.pow_le_pow_left hp 4
        omega
    · rintro ⟨h, _⟩
      rw [hodd] at h
      exact (by decide : ¬ 165 ≤ (39 : ℕ).log2) h
    · omega
  · intro hn
    have hn' := (mem_filter.mp hn).2
    exact hn' (fitsStrictTwoPrimeCatalogue_of_thirtyThree_or_thirtyFive_or_thirtyNine hm (Or.inr (Or.inr hodd)))

end Erdos1160
