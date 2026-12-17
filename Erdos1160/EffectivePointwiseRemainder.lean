module

public import Erdos1160.EffectivePointwiseTail

import Erdos1160.BinaryValuationTwoChiefBudget
import Erdos1160.FiveFactorPointwise
import Erdos1160.FourTimesOddPointwise
import Erdos1160.OddFifteenPointwise
import Erdos1160.PointwiseFirstDyadic
import Erdos1160.PointwiseLargePrimeReduction
import Erdos1160.PointwiseEleven
import Erdos1160.PrimePowerOddPartsPointwise
import Erdos1160.TwiceOddPointwise

/-!
# The remaining pointwise comparison below the effective cutoff
-/

@[expose] public section

namespace Erdos1160

/-- Under the radical-free census, the original pointwise comparison is
equivalent to two bounded comparisons. From exponent twelve through 35739,
orders with at least six prime factors, divisible by eight or twelve, remain at their first
dyadic cutoff. From exponent 35740 to `2 ^ 97`, the remaining comparison
bounds nonsolvable classes at orders divisible by eight or twelve whose odd part is
above 949 and has at least two distinct prime factors. -/
theorem pointwise_iff_effective_remainder (hcensus : RadicalFreeGroupCountBound) :
    (∀ n m : ℕ, 0 < n → n ≤ 2 ^ m → g n ≤ g (2 ^ m)) ↔
      (∀ a q : ℕ, 2 ≤ a → 1 < q → Odd q → (3 ≤ a ∨ 3 ∣ q) →
        12 ≤ a + Nat.clog 2 q → a + Nat.clog 2 q < 35740 →
        6 ≤ (2 ^ a * q).primeFactorsList.length →
        (a = 2 → 57 ≤ a + Nat.clog 2 q → ¬ IsPrimePow q) →
        (q.Prime → q ≤ 2 ^ a) →
        (q = 3 → a < 25018) →
        g (2 ^ a * q) ≤ g (2 ^ (a + Nat.clog 2 q))) ∧
      (∀ m n : ℕ, 35740 ≤ m → m < 2 ^ 97 → 0 < n → n < 2 ^ m →
        (8 ∣ n ∨ 12 ∣ n) → 6 ≤ n.primeFactorsList.length → 949 < oddPart n → 2 ≤ (oddPart n).primeFactors.card →
        gWith (fun G => ¬ Group.IsSolvable G) n ≤
          g (2 ^ m) - gWith (fun G => Group.IsSolvable G) n) := by
  constructor
  · intro h
    constructor
    · intro a q _ hq ho _ _ _ _ _ _ _
      exact pointwise_iff_at_first_dyadic.mp h a q hq ho
    · intro m n hm _ hn hnm hd _ hq hcard
      have heven : Even n := even_iff_two_dvd.mpr (by omega)
      exact (pointwise_iff_mixed_prime_nonsolvable_count hm).mp
        (fun k hk hkm => h k m hk hkm) n hn hnm heven (by omega) hcard
  · rintro ⟨hearly, hmiddle⟩
    apply pointwise_iff_at_first_dyadic.mpr
    intro a q hq ho
    let m := a + Nat.clog 2 q
    have hn : 0 < 2 ^ a * q := Nat.mul_pos (Nat.two_pow_pos a) ho.pos
    have hnm : 2 ^ a * q ≤ 2 ^ m := by
      rw [show m = a + Nat.clog 2 q from rfl, pow_add]
      exact Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide) q)
    by_cases hhigh : 2 ^ 97 ≤ m
    · exact pointwise_of_radical_free_census_of_two_pow_ninety_seven_le hcensus hn hnm hhigh
    by_cases hm : 35740 ≤ m
    · apply (pointwise_iff_mixed_prime_nonsolvable_count hm).mpr _ _ hn hnm
      intro n hn hnm heven hq hcard
      by_cases hf : n.primeFactorsList.length ≤ 5
      · have hcount := g_le_g_two_pow_of_primeFactorsList_length_le_five hn hnm.le hf
        rw [g_eq_solvable_add_nonsolvable] at hcount
        omega
      by_cases hd : 8 ∣ n ∨ 12 ∣ n
      · by_cases hsmall : oddPart n ≤ 949
        · have hcount := g_le_g_two_pow_of_odd_part_le_949 hn hnm.le hm hsmall
          rw [g_eq_solvable_add_nonsolvable] at hcount
          omega
        · exact hmiddle m n hm (Nat.lt_of_not_ge hhigh) hn hnm hd (by omega)
            (Nat.lt_of_not_ge hsmall) hcard
      · have hcount := g_le_g_two_pow_of_not_eight_or_twelve_dvd
          (fun h => hd (Or.inl h)) (fun h => hd (Or.inr h)) hnm.le
        rw [g_eq_solvable_add_nonsolvable] at hcount
        omega
    by_cases h₁₁ : m ≤ 11
    · exact pointwise_le_eleven hn hnm h₁₁
    by_cases ha : a = 0
    · rw [ha, pow_zero, one_mul, Nat.zero_add]
      exact g_odd_le_g_two_pow ho (Nat.le_pow_clog (by decide) q)
    by_cases ha₁ : a = 1
    · subst a
      rw [pow_one] at hnm ⊢
      exact g_two_mul_odd_le_g_two_pow ho hnm
    by_cases hthree : q = 3 ∧ 25018 ≤ a
    · rw [hthree.1]
      change g (2 ^ a * 3) ≤ g (2 ^ (a + 2))
      simpa only [mul_comm 3] using g_three_mul_two_pow_le_of_25018_le hthree.2
    by_cases hf : (2 ^ a * q).primeFactorsList.length ≤ 5
    · exact g_le_g_two_pow_of_primeFactorsList_length_le_five hn hnm hf
    by_cases hp : a = 2 ∧ 57 ≤ m ∧ IsPrimePow q
    · rcases hp with ⟨rfl, hm₅₇, hpq⟩
      exact g_four_mul_prime_power_le_of_fifty_seven_le ho hpq hnm hm₅₇
    by_cases hl : q.Prime ∧ 2 ^ a < q
    · exact g_two_pow_mul_prime_le_g_two_pow_of_two_pow_lt hl.1 hl.2 hnm
    by_cases hd : 3 ≤ a ∨ 3 ∣ q
    · exact hearly a q (by omega) hq ho hd (by omega) (Nat.lt_of_not_ge hm) (by omega)
        (fun ha₂ hm₅₇ hpq => hp ⟨ha₂, hm₅₇, hpq⟩)
        (fun hprime => Nat.le_of_not_gt fun hlt => hl ⟨hprime, hlt⟩) (by omega)
    have ha₂ : a = 2 := by omega
    subst a
    exact g_four_mul_odd_le_g_two_pow_of_not_three_dvd ho (fun h => hd (Or.inr h)) hnm

/-- Under the radical-free census, it suffices to test the first dyadic cutoff
of the remaining orders. Every prime factor must be at most its cofactor. At
the higher cutoffs only nonsolvable classes with large mixed odd part remain. -/
theorem pointwise_iff_effective_large_prime_remainder (hcensus : RadicalFreeGroupCountBound) :
    (∀ n m : ℕ, 0 < n → n ≤ 2 ^ m → g n ≤ g (2 ^ m)) ↔
      ∀ n : ℕ, 0 < n → (8 ∣ n ∨ 12 ∣ n) → 6 ≤ n.primeFactorsList.length →
        1 < oddPart n → (∀ p ∈ n.primeFactors, p ^ 2 ≤ n) →
        let m := Nat.clog 2 n
        12 ≤ m → m < 2 ^ 97 →
          (m < 35740 → (oddPart n = 3 → n.factorization 2 < 25018) →
            (n.factorization 2 = 2 → 57 ≤ m → ¬ IsPrimePow (oddPart n)) → g n ≤ g (2 ^ m)) ∧
          (35740 ≤ m → 949 < oddPart n → 2 ≤ (oddPart n).primeFactors.card →
            gWith (fun G => ¬ Group.IsSolvable G) n ≤
              g (2 ^ m) - gWith (fun G => Group.IsSolvable G) n) := by
  constructor
  · intro h n hn _ _ _ _
    dsimp only
    intro _ _
    have hcount := h n _ hn (Nat.le_pow_clog (by decide) n)
    refine ⟨fun _ _ _ => hcount, ?_⟩
    intro _ _ _
    rw [g_eq_solvable_add_nonsolvable] at hcount
    omega
  · intro h
    apply pointwise_iff_no_large_prime_remainder.mpr
    intro n hn hd hf hq hprime
    let m := Nat.clog 2 n
    have hnm : n ≤ 2 ^ m := Nat.le_pow_clog (by decide) n
    by_cases hsmall : m ≤ 11
    · exact pointwise_le_eleven hn hnm hsmall
    by_cases hhigh : 2 ^ 97 ≤ m
    · exact pointwise_of_radical_free_census_of_two_pow_ninety_seven_le hcensus hn hnm hhigh
    obtain ⟨hearly, hlate⟩ := h n hn hd hf hq hprime (by change 12 ≤ m; omega)
      (Nat.lt_of_not_ge hhigh)
    by_cases hm : 35740 ≤ m
    · by_cases hs : oddPart n ≤ 949
      · exact g_le_g_two_pow_of_odd_part_le_949 hn hnm hm hs
      by_cases hp : IsPrimePow (oddPart n)
      · obtain ⟨p, e, hpp, _, he⟩ := (isPrimePow_nat_iff _).mp hp
        exact g_le_g_two_pow_of_prime_power_oddPart hm hn hnm hpp he.symm
      have hcard := Finset.one_lt_card_iff_nontrivial.mpr
        ((Nat.not_isPrimePow_iff_nontrivial_of_two_le hq).mp hp)
      have hnon := hlate hm (Nat.lt_of_not_ge hs) hcard
      have hnlt : n < 2 ^ m := hnm.lt_of_ne (fun he => by rw [he, oddPart_two_pow] at hq; omega)
      have hsol := mul_solvable_count_le_of_large_oddPart (by omega) hn hnlt (by omega)
      change g n ≤ g (2 ^ m)
      rw [g_eq_solvable_add_nonsolvable]
      change _ ≤ g (2 ^ m) - _ at hnon
      omega
    have hsplit := two_pow_mul_oddPart n
    by_cases hthree : oddPart n = 3 ∧ 25018 ≤ n.factorization 2
    · rw [hthree.1, mul_comm] at hsplit
      have hfirst : n.factorization 2 + 2 ≤ m := by
        have hlt : 2 ^ (n.factorization 2 + 1) < 2 ^ m := by
          rw [pow_succ]
          have hpos := Nat.two_pow_pos (n.factorization 2)
          omega
        have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
        omega
      exact (congrArg g hsplit.symm).le.trans
        ((g_three_mul_two_pow_le_of_25018_le hthree.2).trans (g_pow_mono hfirst))
    by_cases htwo : n.factorization 2 = 2 ∧ 57 ≤ m ∧ IsPrimePow (oddPart n)
    · rw [htwo.1] at hsplit
      change 4 * oddPart n = n at hsplit
      have hcount := g_four_mul_prime_power_le_of_fifty_seven_le (odd_oddPart hn.ne') htwo.2.2
        (hsplit.le.trans hnm) htwo.2.1
      rwa [hsplit] at hcount
    exact hearly (Nat.lt_of_not_ge hm) (by omega)
      (fun h₂ hm₅₇ hp => htwo ⟨h₂, hm₅₇, hp⟩)

end Erdos1160

/-- info: 'Erdos1160.pointwise_iff_effective_remainder' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.pointwise_iff_effective_remainder

/-- info: 'Erdos1160.pointwise_iff_effective_large_prime_remainder' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.pointwise_iff_effective_large_prime_remainder
