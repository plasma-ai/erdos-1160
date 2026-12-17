module

public import Erdos1160.Classes

import Erdos1160.Order1800Sylow
import Erdos1160.OrderSeventyTwoFifty
import Erdos1160.OrderThreeHundredSixtySharp
import Erdos1160.SolvableChiefFactor
import Erdos1160.SolvableChiefFactorRecurrence
import Mathlib.GroupTheory.Nilpotent

/-!
# Groups of order 1800

A normal subgroup of order five or twenty-five contains an elementary
abelian chief factor. The two possible chief factor orders give quotients
of order 360 and 72.
-/

@[expose] public section

namespace Erdos1160

private theorem order1800_five_chief_factor (G : FiniteGrp.{0}) (hG : Nat.card G = 1800) :
    HasElementaryChiefFactorWithQuotient (fun _ => True) 5 1 360 G ∨
      HasElementaryChiefFactorWithQuotient (fun _ => True) 5 2 72 G := by
  obtain ⟨K, hKnormal, hKcard⟩ := order1800_normal_five_or_twenty_five hG
  let : K.Normal := hKnormal
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hKdiv : Nat.card K ∣ 5 ^ 2 := by
    rcases hKcard with h | h <;> rw [h] <;> decide
  let : Group.IsNilpotent K := (IsPGroup.of_card_dvd_pow (p := 5) (n := 2) hKdiv).isNilpotent
  have hKne : K ≠ ⊥ := K.one_lt_card_iff_ne_bot.mp (by omega)
  obtain ⟨N, p, r, hNnormal, hNK, _, hmin, hp, hr, hNcard, he⟩ :=
    exists_minimal_normal_elementary_abelian K hKne
  let : N.Normal := hNnormal
  have hd : p ^ r ∣ 5 ^ 2 := hNcard ▸ (Subgroup.card_dvd_of_le hNK).trans hKdiv
  have hpd : p ∣ 5 ^ 2 := (pow_one p ▸ pow_dvd_pow p (show 1 ≤ r by omega)).trans hd
  have hp5 : p = 5 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).mp (hp.dvd_of_dvd_pow hpd)
  subst p
  have hrank : r = 1 ∨ r = 2 := by
    have hlt : ¬ 3 ≤ r := fun h =>
      (by decide : ¬ (5 : ℕ) ^ 3 ∣ 5 ^ 2) ((pow_dvd_pow 5 h).trans hd)
    omega
  have hprod : 5 ^ r * Nat.card (G ⧸ N) = 1800 := by
    rw [← hNcard, ← N.index_eq_card, N.card_mul_index, hG]
  rcases hrank with rfl | rfl
  · change 5 * Nat.card (G ⧸ N) = 1800 at hprod
    exact Or.inl ⟨N, hNnormal, by omega, trivial, he, hmin⟩
  · change 25 * Nat.card (G ⧸ N) = 1800 at hprod
    exact Or.inr ⟨N, hNnormal, by omega, trivial, he, hmin⟩

/-- There are at most 513,352,800 isomorphism classes of groups of order 1800. -/
theorem g_one_thousand_eight_hundred_le : g 1800 ≤ 513352800 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let A := HasElementaryChiefFactorWithQuotient (fun _ => True) 5 1 360
  let B := HasElementaryChiefFactorWithQuotient (fun _ => True) 5 2 72
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 1800} ⊆
      classesWith A 1800 ∪ classesWith B 1800 := by
    rintro _ ⟨G, hG, rfl⟩
    rcases order1800_five_chief_factor G hG with h | h
    · exact Or.inl ⟨G, ⟨hG, h⟩, rfl⟩
    · exact Or.inr ⟨G, ⟨hG, h⟩, rfl⟩
  have hall (q : ℕ) : gWith (fun _ => True) q = g q := by simp [gWith, g]
  have hA : gWith A 1800 ≤ g 360 * 1800 := by
    have h := gWith_elementary_chief_factor_with_quotient_le (fun _ => True) 5 1 360 (by decide)
    rw [hall, show (5 : ℕ) ^ 1 * 360 = 1800 by decide,
      show 360 * 5 ^ (1 * ((360 : ℕ).factorization 5 + 1).choose 2) = 1800 by decide +kernel] at h
    exact h
  have hB : gWith B 1800 ≤ g 72 * 72 := by
    have h := gWith_elementary_chief_factor_with_quotient_le (fun _ => True) 5 2 72 (by decide)
    rw [hall, show (5 : ℕ) ^ 2 * 72 = 1800 by decide,
      show 72 * 5 ^ (2 * ((72 : ℕ).factorization 5 + 1).choose 2) = 72 by decide +kernel] at h
    exact h
  calc
    g 1800 ≤ (classesWith A 1800 ∪ classesWith B 1800).ncard :=
      Set.ncard_le_ncard hcover ((classesWith_finite A 1800).union (classesWith_finite B 1800))
    _ ≤ gWith A 1800 + gWith B 1800 := Set.ncard_union_le _ _
    _ ≤ g 360 * 1800 + g 72 * 72 := Nat.add_le_add hA hB
    _ ≤ 285194 * 1800 + 50 * 72 := Nat.add_le_add
      (Nat.mul_le_mul_right _ g_three_hundred_sixty_le_285194)
      (Nat.mul_le_mul_right _ g_seventy_two_le_fifty)
    _ = 513352800 := by decide

end Erdos1160

/-- info: 'Erdos1160.g_one_thousand_eight_hundred_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_one_thousand_eight_hundred_le
