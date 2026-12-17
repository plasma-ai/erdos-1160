module

public import Erdos1160.Classes
public import Erdos1160.Hypotheses
public import Mathlib.Data.Nat.Prime.Basic

/-!
# Splitting the orders below a power of two by odd part

Every order below `2^m` is a smaller power of two or has an odd part `b > 1`.
Every such `b` is `3`, one of `5, 7, 11, 13`, one of `9, 15`, or at least `17`.
The five tail bounds therefore cover all orders with nontrivial odd part, and
their fractions `1/8 + 1/8 + 1/8 + 1/4 + 1/4` add up to `7/8`.
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- A positive integer is the product of its power of two and its odd part. -/
theorem two_pow_mul_oddPart (n : ℕ) : 2 ^ n.factorization 2 * oddPart n = n :=
  Nat.ordProj_mul_ordCompl_eq_self n 2

/-- The odd part of a positive integer is odd. -/
theorem odd_oddPart {n : ℕ} (hn : n ≠ 0) : Odd (oddPart n) :=
  Nat.coprime_two_left.1 (Nat.coprime_ordCompl Nat.prime_two hn)

/-- A power of two has odd part one. -/
theorem oddPart_two_pow (k : ℕ) : oddPart (2 ^ k) = 1 := by
  simp [oddPart, Nat.Prime.factorization_self Nat.prime_two]

/-- An integer with odd part one is a power of two. -/
theorem eq_two_pow_of_oddPart_eq_one {n : ℕ} (h : oddPart n = 1) : n = 2 ^ n.factorization 2 := by
  have := two_pow_mul_oddPart n
  rw [h, mul_one] at this
  exact this.symm

/-- The orders with odd part one below `2^m` contribute at most `g(1) + ... + g(2^(m-1))`. -/
theorem sum_oddPart_one_le (f : ℕ → ℕ) (m : ℕ) :
    ∑ n ∈ Ico 1 (2 ^ m) with oddPart n = 1, f n ≤ ∑ r ∈ range m, f (2 ^ r) := by
  have hsub : {n ∈ Ico 1 (2 ^ m) | oddPart n = 1} ⊆ (range m).image (2 ^ ·) := by
    intro n hn
    simp only [mem_filter, mem_Ico] at hn
    obtain ⟨⟨-, hlt⟩, h1⟩ := hn
    rw [eq_two_pow_of_oddPart_eq_one h1] at hlt ⊢
    exact mem_image.2 ⟨_, mem_range.2 ((Nat.pow_lt_pow_iff_right (by norm_num)).1 hlt), rfl⟩
  calc ∑ n ∈ Ico 1 (2 ^ m) with oddPart n = 1, f n
      ≤ ∑ n ∈ (range m).image (2 ^ ·), f n := sum_le_sum_of_subset hsub
    _ = ∑ r ∈ range m, f (2 ^ r) :=
        sum_image fun _ _ _ _ h => Nat.pow_right_injective le_rfl h

/-- The orders with nontrivial odd part split into the five families of the tail bounds. -/
theorem sum_oddPart_ne_one_le (m : ℕ) :
    ∑ n ∈ Ico 1 (2 ^ m) with oddPart n ≠ 1, g n ≤
      ∑ n ∈ Ico 1 (2 ^ m) with oddPart n = 3, g n +
      ∑ n ∈ Ico 1 (2 ^ m) with oddPart n ∈ ({5, 7, 11, 13} : Finset ℕ), g n +
      ∑ n ∈ Ico 1 (2 ^ m) with oddPart n ∈ ({9, 15} : Finset ℕ),
        gWith (fun G => Group.IsSolvable G) n +
      ∑ n ∈ Ico 1 (2 ^ m) with oddPart n ∈ ({9, 15} : Finset ℕ),
        gWith (fun G => ¬ Group.IsSolvable G) n +
      ∑ n ∈ Ico 1 (2 ^ m) with 17 ≤ oddPart n, g n := by
  simp only [sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun n hn => ?_
  have hn0 : n ≠ 0 := by simp only [mem_Ico] at hn; omega
  obtain ⟨c, hc⟩ := odd_oddPart hn0
  have hsplit := g_eq_solvable_add_nonsolvable n
  by_cases h17 : 17 ≤ oddPart n
  · have h1 : oddPart n ≠ 1 := by omega
    simp [h17, h1]
  · have hc7 : c ≤ 7 := by omega
    rw [hc]
    interval_cases c <;> simp [hsplit]

/-- The five tail bounds give `8 * (orders with nontrivial odd part) ≤ 7 * g(2^m)`. -/
theorem sum_oddPart_ne_one_le_seven_eighths {M : ℕ} (hodd : OddPartBounds M) {m : ℕ}
    (hm : M ≤ m) : 8 * ∑ n ∈ Ico 1 (2 ^ m) with oddPart n ≠ 1, g n ≤ 7 * g (2 ^ m) := by
  have h := sum_oddPart_ne_one_le m
  have h3 := hodd.three m hm
  have hp := hodd.smallPrime m hm
  have hs := hodd.solvable m hm
  have hn := hodd.nonsolvable m hm
  have hl := hodd.large m hm
  omega

end Erdos1160
