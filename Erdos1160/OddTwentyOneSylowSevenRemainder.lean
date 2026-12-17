module

public import Erdos1160.OddTwentyOneEightSylowSevenCount

import all Erdos1160.NonsolvableOddTwentyOneSylowSeven
import Erdos1160.External.Burnside.Burnside
import Mathlib.Tactic.NormNum

/-!
# The Sylow seven counts remaining at odd part twenty-one
-/

@[expose] public section

namespace Erdos1160

variable {Q : Type*} [Group Q] [Finite Q]

local instance oddTwentyOneSylowSevenPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance oddTwentyOneSylowSevenPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
local instance oddTwentyOneSylowSevenPrimeSeven : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

private theorem two_pow_modEq_seven (v : ℕ) :
    (2 : ℕ) ^ v ≡ 2 ^ (v % 3) [MOD 7] := by
  have hperiod : ((2 : ℕ) ^ 3) ^ (v / 3) ≡ 1 [MOD 7] := by
    simpa only [one_pow] using Nat.ModEq.pow (v / 3) (by decide : (2 : ℕ) ^ 3 ≡ 1 [MOD 7])
  calc
    _ = 2 ^ (v % 3) * (2 ^ 3) ^ (v / 3) := by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    _ ≡ 2 ^ (v % 3) * 1 [MOD 7] := hperiod.mul_left _
    _ = _ := Nat.mul_one _

/-- The Sylow seven count is a power of eight. Its exponent is bounded by
one third of the binary exponent of the group order. -/
theorem exists_sylow_seven_count_pow_eight_of_odd_twenty_one {u : ℕ}
    (hQ : Nat.card Q = 2 ^ u * 21) :
    ∃ j, 3 * j ≤ u ∧ Nat.card (Sylow 7 Q) = 8 ^ j := by
  let P : Sylow 7 Q := default
  have hd := P.card_dvd_index
  rw [(sylow_seven_card_index_of_nonsolvable_odd_twenty_one P hQ).2] at hd
  obtain ⟨c, b, hc, hb, he⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  obtain ⟨v, hvu, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hb
  have hm := card_sylow_modEq_one 7 Q
  rw [he] at hm
  have hvlt : v % 3 < 3 := Nat.mod_lt _ (by decide)
  have hcases : v % 3 = 0 ∨ v % 3 = 1 ∨ v % 3 = 2 := by omega
  rcases (Nat.dvd_prime Nat.prime_three).mp hc with rfl | rfl
  · have hp : (2 : ℕ) ^ v ≡ 1 [MOD 7] := by simpa only [one_mul] using hm
    have hr := (two_pow_modEq_seven v).symm.trans hp
    have hv0 : v % 3 = 0 := by
      rcases hcases with h | h | h
      · exact h
      · norm_num [Nat.ModEq, h] at hr
      · norm_num [Nat.ModEq, h] at hr
    have hv : 3 * (v / 3) = v := by
      simpa only [hv0, zero_add] using Nat.mod_add_div v 3
    refine ⟨v / 3, by rw [hv]; exact hvu, ?_⟩
    calc
      _ = (2 : ℕ) ^ v := by simpa only [one_mul] using he
      _ = 8 ^ (v / 3) := by
        rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_mul, hv]
  · have hr := ((two_pow_modEq_seven v).mul_left 3).symm.trans hm
    rcases hcases with h | h | h <;> norm_num [Nat.ModEq, h] at hr

/-- A group of odd part twenty-one has one, eight, or at least sixty-four
Sylow seven subgroups. -/
theorem card_sylow_seven_eq_one_or_eight_or_ge_sixty_four_of_odd_twenty_one {u : ℕ}
    (hQ : Nat.card Q = 2 ^ u * 21) :
    Nat.card (Sylow 7 Q) = 1 ∨ Nat.card (Sylow 7 Q) = 8 ∨ 64 ≤ Nat.card (Sylow 7 Q) := by
  obtain ⟨j, _, hj⟩ := exists_sylow_seven_count_pow_eight_of_odd_twenty_one hQ
  by_cases h0 : j = 0
  · exact Or.inl (by simpa only [h0, pow_zero] using hj)
  by_cases h1 : j = 1
  · exact Or.inr (Or.inl (by simpa only [h1, pow_one] using hj))
  refine Or.inr (Or.inr ?_)
  rw [hj, show (64 : ℕ) = 8 ^ 2 by decide]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- The nonsolvable groups outside the eight-point action have at least
sixty-four Sylow seven subgroups. -/
theorem card_sylow_seven_ge_sixty_four_of_nonsolvable_odd_twenty_one {u : ℕ}
    (hQ : Nat.card Q = 2 ^ u * 21) (hNS : ¬ Group.IsSolvable Q)
    (hne : Nat.card (Sylow 7 Q) ≠ 8) :
    64 ≤ Nat.card (Sylow 7 Q) := by
  rcases card_sylow_seven_eq_one_or_eight_or_ge_sixty_four_of_odd_twenty_one hQ with h | h | h
  · let : Subsingleton (Sylow 7 Q) := Finite.card_le_one_iff_subsingleton.mp h.le
    let P : Sylow 7 Q := default
    let : P.toSubgroup.Normal := P.normal_of_subsingleton
    obtain ⟨hP, hindex⟩ := sylow_seven_card_index_of_nonsolvable_odd_twenty_one P hQ
    let : Group.IsNilpotent P :=
      (IsPGroup.of_card (p := 7) (n := 1) (by simpa only [pow_one] using hP)).isNilpotent
    have hquot : Nat.card (Q ⧸ P.toSubgroup) = 2 ^ u * 3 ^ 1 := by
      rw [← P.toSubgroup.index_eq_card, hindex, pow_one, mul_comm]
    let : Group.IsSolvable (Q ⧸ P.toSubgroup) := burnside_solvable hquot
    exact (hNS (Group.isSolvable_of_subgroup_quotient P.toSubgroup)).elim
  · exact (hne h).elim
  · exact h

/-- Outside the counted family, a nonsolvable group of odd part twenty-one
has a binary core quotient of order at least 1344. -/
theorem odd_twenty_one_core_size_of_nonsolvable_uncovered
    {E : FiniteGrp.{0}} {a : ℕ} (P : Sylow 2 E) (hE : Nat.card E = 2 ^ a * 21)
    (hNS : ¬ Group.IsSolvable E)
    (hother : ¬ HasNonsolvableBinaryCoreQuotientWithEightSylowSeven E) :
    64 ≤ Nat.card (Sylow 7 (E ⧸ P.normalCore)) ∧ 1344 ≤ Nat.card (E ⧸ P.normalCore) := by
  obtain ⟨u, _, hQ, _⟩ := exists_card_sylow_core_quotient P hE (by decide)
  have hNSQ : ¬ Group.IsSolvable (E ⧸ P.normalCore) :=
    fun h => hNS ((isSolvable_iff_sylow_core_quotient P).2 h)
  have hne : Nat.card (Sylow 7 (E ⧸ P.normalCore)) ≠ 8 := fun h => hother ⟨P, hNSQ, h⟩
  have h64 := card_sylow_seven_ge_sixty_four_of_nonsolvable_odd_twenty_one hQ hNSQ hne
  obtain ⟨j, hjle, hj⟩ := exists_sylow_seven_count_pow_eight_of_odd_twenty_one hQ
  have hj2 : 2 ≤ j := by
    by_contra! h
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> norm_num [hj] at h64
  have hu : 6 ≤ u := by omega
  refine ⟨h64, ?_⟩
  rw [hQ, show (1344 : ℕ) = 2 ^ 6 * 21 from rfl]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hu)

end Erdos1160

/-- info: 'Erdos1160.card_sylow_seven_ge_sixty_four_of_nonsolvable_odd_twenty_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_sylow_seven_ge_sixty_four_of_nonsolvable_odd_twenty_one

/-- info: 'Erdos1160.odd_twenty_one_core_size_of_nonsolvable_uncovered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.odd_twenty_one_core_size_of_nonsolvable_uncovered
