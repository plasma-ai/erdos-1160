module

public import Erdos1160.CumulativeFourteen
public import Erdos1160.FiniteOddNonsolvableCounts
public import Erdos1160.FourTimesOddPointwise
public import Erdos1160.NormalHallPointwise
public import Erdos1160.PointwiseEleven
public import Erdos1160.PointwiseFifteen
public import Erdos1160.PrimePowerOddPartsPointwise
public import Erdos1160.Reduction
public import Erdos1160.SolvableChiefPointwise

/-! # Pointwise comparisons from the finite and normal Hall bounds -/

@[expose] public section

open Finset

namespace Erdos1160

/-- The cumulative comparisons give the pointwise inequality through exponent fourteen. -/
theorem pointwise_le_fourteen {n m : ℕ} (hn : 0 < n) (hnm : n ≤ 2 ^ m)
    (hm : m ≤ 14) : g n ≤ g (2 ^ m) := by
  by_cases h : m ≤ 11
  · exact pointwise_le_eleven hn hnm h
  rcases hnm.lt_or_eq with hlt | rfl
  · exact finitePointwise_of_finiteCumulative finiteCumulative_fifteen m (by omega)
      (by omega) n hn hlt
  · exact le_rfl

/-- Through exponent fifteen, the solvable classes alone satisfy the pointwise inequality. -/
theorem solvable_pointwise_le_fifteen {n m : ℕ} (hn : 0 < n) (hnm : n ≤ 2 ^ m)
    (hm : m ≤ 15) : gWith (fun G => Group.IsSolvable G) n ≤ g (2 ^ m) := by
  rcases hm.lt_or_eq with hlt | rfl
  · refine le_trans ?_ (pointwise_le_fourteen hn hnm (by omega))
    rw [g_eq_solvable_add_nonsolvable n]
    exact Nat.le_add_right _ _
  · exact FiniteRange.solvable_pointwise_fifteen hn hnm

/-- The solvable comparison at small cutoffs, at large cutoffs and in the range of
the cubic chief-factor bound. -/
theorem solvable_pointwise_of_range {n m : ℕ} (hn : 0 < n) (hnm : n ≤ 2 ^ m)
    (h : m ≤ 15 ∨ 35740 ≤ m ∨ 4 * n.factorization 2 + 16 ≤ 3 * m ∨
      27 ≤ m ∧ 4 * n.factorization 2 + 12 ≤ 3 * m) :
    gWith (fun G => Group.IsSolvable G) n ≤ g (2 ^ m) := by
  by_cases hm : m ≤ 15
  · exact solvable_pointwise_le_fifteen hn hnm hm
  by_cases hlarge : 35740 ≤ m
  · by_cases hq : oddPart n < 33
    · have hg := g_le_g_two_pow_of_oddPart_lt_thirty_three hn hnm hlarge hq
      rw [g_eq_solvable_add_nonsolvable n] at hg
      exact le_trans (Nat.le_add_right _ _) hg
    · have hlt : n < 2 ^ m := hnm.lt_of_ne fun he => by
        rw [he, oddPart_two_pow] at hq
        omega
      have hs := mul_solvable_count_le_of_large_oddPart (by omega) hn hlt (by omega)
      omega
  · exact solvable_pointwise_of_binary_exponent hn hnm (by omega) (by omega) (by omega)

/-- Burnside's theorem gives the full comparison in the same range whenever
the order has at most two distinct prime divisors. -/
theorem pointwise_of_two_prime_divisors {n m : ℕ} (hn : 0 < n) (hnm : n ≤ 2 ^ m)
    (hp : n.primeFactors.card ≤ 2)
    (h : m ≤ 15 ∨ 35740 ≤ m ∨ 4 * n.factorization 2 + 16 ≤ 3 * m ∨
      27 ≤ m ∧ 4 * n.factorization 2 + 12 ≤ 3 * m) :
    g n ≤ g (2 ^ m) := by
  rw [g_eq_solvable_add_nonsolvable n, gWith_nonsolvable_eq_zero_of_primeFactors_card_le_two hp,
    add_zero]
  exact solvable_pointwise_of_range hn hnm h

private theorem no_binary_witness_of_coprime {a q : ℕ} (hq : Odd q)
    (hf : ∀ i, 1 ≤ i → i ≤ a → q.Coprime (2 ^ i - 1)) :
    ¬ HasFrobeniusPrimeWitness (2 ^ a * q) 2 := by
  have he : (2 ^ a * q).factorization 2 = a := by
    rw [Nat.factorization_mul (by positivity) hq.pos.ne', Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd hq.not_two_dvd_nat, add_zero]
  rintro ⟨p, hp, hne, i, hi, hd⟩
  rw [he, mem_Icc] at hi
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hpq : p ∣ q := (hprime.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hp)).resolve_left
    fun h => hne ((Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp (hprime.dvd_of_dvd_pow h))
  exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hprime, hpq, hd⟩ (hf i hi.1 hi.2)

/-- When the odd part is coprime to the short cyclotomic factors at two,
all classes at this order are solvable. The normal complement estimate also
applies beyond the range of the general solvable bound. -/
theorem pointwise_of_coprime {a q m : ℕ} (hq : Odd q) (hnm : 2 ^ a * q ≤ 2 ^ m)
    (hf : ∀ i, 1 ≤ i → i ≤ a → q.Coprime (2 ^ i - 1))
    (h : m ≤ 15 ∨ 35740 ≤ m ∨ 4 * a + 16 ≤ 3 * m ∨
      27 ≤ m ∧ 4 * a + 12 ≤ 3 * m ∨ a + 12 ≤ m ∧ 6 * a + 22 ≤ 5 * m) :
    g (2 ^ a * q) ≤ g (2 ^ m) := by
  by_cases hs : m ≤ 15 ∨ 35740 ≤ m ∨ 4 * a + 16 ≤ 3 * m ∨ 27 ≤ m ∧ 4 * a + 12 ≤ 3 * m
  · have hz := FiniteRange.gWith_nonsolvable_eq_zero_of_no_binary_witness
      (no_binary_witness_of_coprime hq hf)
    rw [g_eq_solvable_add_nonsolvable (2 ^ a * q), hz, add_zero]
    apply solvable_pointwise_of_range (Nat.mul_pos (Nat.two_pow_pos _) hq.pos) hnm
    rw [Nat.factorization_mul (by positivity) hq.pos.ne', Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd hq.not_two_dvd_nat, add_zero]
    exact hs
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show a ≤ m by omega)
  rw [pow_add] at hnm
  have hqk := Nat.le_of_mul_le_mul_left hnm (Nat.two_pow_pos a)
  exact g_two_pow_mul_odd_le_of_coprime hq hqk hf (by omega) (by omega) (by omega) (by omega)

/-- Excluding the multiples of 12, 32, 56 and 80 suffices at every cutoff. -/
theorem pointwise_of_not_dvd {n m : ℕ} (hnm : n ≤ 2 ^ m)
    (h₁₂ : ¬ 12 ∣ n) (h₃₂ : ¬ 32 ∣ n) (h₅₆ : ¬ 56 ∣ n) (h₈₀ : ¬ 80 ∣ n) :
    g n ≤ g (2 ^ m) := by
  by_cases h₈ : 8 ∣ n
  · by_cases h₁₆ : 16 ∣ n
    · obtain ⟨q, rfl⟩ := h₁₆
      have ho : Odd q := by rw [Nat.odd_iff]; omega
      have hc : q.Coprime 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)).symm
      apply pointwise_of_coprime (a := 4) ho hnm _ (by omega)
      intro i hi hi'
      interval_cases i
      · exact Nat.coprime_one_right _
      · exact hc
      · exact ((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr (by omega)).symm
      · exact (Nat.coprime_mul_iff_right.mpr
          ⟨hc, ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr (by omega)).symm⟩)
    · obtain ⟨q, rfl⟩ := h₈
      have ho : Odd q := by rw [Nat.odd_iff]; omega
      apply pointwise_of_coprime (a := 3) ho hnm _ (by omega)
      intro i hi hi'
      interval_cases i
      · exact Nat.coprime_one_right _
      · exact (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)).symm
      · exact ((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr (by omega)).symm
  · exact g_le_g_two_pow_of_not_eight_or_twelve_dvd h₈ h₁₂ hnm

end Erdos1160

/-- info: 'Erdos1160.pointwise_of_not_dvd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.pointwise_of_not_dvd

/-- info: 'Erdos1160.solvable_pointwise_of_range' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.solvable_pointwise_of_range

/-- info: 'Erdos1160.pointwise_of_two_prime_divisors' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.pointwise_of_two_prime_divisors
