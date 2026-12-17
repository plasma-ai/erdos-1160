module

public import Erdos1160.OddPartFiveTailWeight
public import Erdos1160.SmallPrimeBothNonnormalTail

/-!
# The weighted tail for four small odd primes
-/

@[expose] public section

open Finset

namespace Erdos1160

private theorem smallPrimeBothNonnormalBound_of_prime_budgets {T : ℕ}
    (hbudget : ∀ {p m : ℕ}, p ∈ ({5, 7, 11, 13} : Finset ℕ) → T ≤ m →
      128 * (∑ n ∈ Ico 1 (2 ^ m) with oddPart n = p,
        gWith (fun G => ¬ HasNormalPrime p G ∧ ¬ HasNormalSylowTwo G) n) ≤ g (2 ^ m)) :
    SmallPrimeBothNonnormalBound T := by
  intro m hm
  let f (p n : ℕ) := gWith (fun G => ¬ HasNormalPrime p G ∧ ¬ HasNormalSylowTwo G) n
  have h5 := hbudget (p := 5) (by decide) hm
  have h7 := hbudget (p := 7) (by decide) hm
  have h11 := hbudget (p := 11) (by decide) hm
  have h13 := hbudget (p := 13) (by decide) hm
  have hsplit :
      (∑ n ∈ Ico 1 (2 ^ m) with oddPart n ∈ ({5, 7, 11, 13} : Finset ℕ),
        gWith (fun G => ¬ ((oddPart n).Prime ∧ HasNormalPrime (oddPart n) G) ∧
          ¬ HasNormalSylowTwo G) n) =
      (∑ n ∈ Ico 1 (2 ^ m) with oddPart n = 5, f 5 n) +
      (∑ n ∈ Ico 1 (2 ^ m) with oddPart n = 7, f 7 n) +
      (∑ n ∈ Ico 1 (2 ^ m) with oddPart n = 11, f 11 n) +
      (∑ n ∈ Ico 1 (2 ^ m) with oddPart n = 13, f 13 n) := by
    simp only [sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro n _
    by_cases h5 : oddPart n = 5
    · simp [h5, f, show Nat.Prime 5 by decide]
    by_cases h7 : oddPart n = 7
    · simp [h7, f, show Nat.Prime 7 by decide]
    by_cases h11 : oddPart n = 11
    · simp [h11, f, show Nat.Prime 11 by decide]
    by_cases h13 : oddPart n = 13
    · simp [h13, f, show Nat.Prime 13 by decide]
    simp [h5, h7, h11, h13]
  rw [hsplit]
  dsimp only [f]
  omega

/-- The pointwise kernel weights for each of the four primes give the combined
bound for groups with neither Sylow subgroup normal. -/
theorem smallPrimeBothNonnormalBound_of_kernel_weights {M C L₁ D₁ L₂ D₂ : ℕ}
    (hpower : PowerUpperBound M C)
    (hweight : ∀ p ∈ ({5, 7, 11, 13} : Finset ℕ), ∀ a,
      gWith (fun G => ¬ HasNormalPrime p G ∧ ¬ HasNormalSylowTwo G) (p * 2 ^ a) ≤
        2 ^ ((a - 1) ^ 2 / 2 + L₁ * (a - 1) + D₁) * g (2 ^ (a - 1)) +
        2 ^ (3 * (a - 2) ^ 2 / 4 + L₂ * (a - 2) + D₂) * g (2 ^ (a - 2))) :
    SmallPrimeBothNonnormalBound (oddPartPrimeKernelWeightCutoff M C 128 L₁ D₁ L₂ D₂) := by
  apply smallPrimeBothNonnormalBound_of_prime_budgets
  intro p m hp hm
  have hdata : p.Prime ∧ 5 ≤ p := by
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> decide
  exact mul_sum_oddPart_prime_neither_le_of_kernel_weights hdata.1 hdata.2 hpower (hweight p hp) hm

/-- A cutoff for the four small primes using the prime-specific linear weights
and the exact binary logarithm for eleven and thirteen. -/
def smallPrimeBothNonnormalKernelWeightCutoff (M C : ℕ) : ℕ :=
  max (oddPartPrimeKernelWeightCutoff M C 128 17 3 33 9)
    (max (M + 5) (max 206 (Nat.clog 2 (2 * 128 * C) + 6)))

/-- Prime-specific pointwise weights give the combined count across the
four small primes. -/
theorem smallPrimeBothNonnormalBound_of_prime_kernel_weights {M C : ℕ}
    (hpower : PowerUpperBound M C)
    (hweight : ∀ p ∈ ({5, 7, 11, 13} : Finset ℕ), ∀ a,
      gWith (fun G => ¬ HasNormalPrime p G ∧ ¬ HasNormalSylowTwo G) (p * 2 ^ a) ≤
        2 ^ ((a - 1) ^ 2 / 2 + 17 * (a - 1) + 3) * g (2 ^ (a - 1)) +
        2 ^ (3 * (a - 2) ^ 2 / 4 + (4 * p + 5) * (a - 2) + 9) * g (2 ^ (a - 2))) :
    SmallPrimeBothNonnormalBound (smallPrimeBothNonnormalKernelWeightCutoff M C) := by
  apply smallPrimeBothNonnormalBound_of_prime_budgets
  intro p m hp hm
  have hdata : p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 := by
    simpa only [mem_insert, mem_singleton] using hp
  have hprime : p.Prime ∧ 5 ≤ p := by
    rcases hdata with rfl | rfl | rfl | rfl <;> decide
  rw [smallPrimeBothNonnormalKernelWeightCutoff, max_le_iff] at hm
  have hbound (L : ℕ) (hL : 4 * p + 5 ≤ L) (a : ℕ) :
      gWith (fun G => ¬ HasNormalPrime p G ∧ ¬ HasNormalSylowTwo G) (p * 2 ^ a) ≤
        2 ^ ((a - 1) ^ 2 / 2 + 17 * (a - 1) + 3) * g (2 ^ (a - 1)) +
        2 ^ (3 * (a - 2) ^ 2 / 4 + L * (a - 2) + 9) * g (2 ^ (a - 2)) := by
    apply (hweight p hp a).trans
    gcongr
  by_cases hp7 : p ≤ 7
  · exact mul_sum_oddPart_prime_neither_le_of_kernel_weights hprime.1 hprime.2 hpower
      (hbound 33 (by omega)) hm.1
  · have hlog : Nat.log 2 p = 3 := by
      rcases hdata with rfl | rfl | rfl | rfl <;> first | omega | decide
    have hp13 : p ≤ 13 := by omega
    obtain ⟨hM, hlim⟩ := max_le_iff.mp hm.2
    exact mul_sum_oddPart_prime_neither_le_of_log_eq_three hprime.1 hlog hpower
      (hbound 57 (by omega)) hM hlim

end Erdos1160

/-- info: 'Erdos1160.smallPrimeBothNonnormalBound_of_kernel_weights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.smallPrimeBothNonnormalBound_of_kernel_weights

/-- info: 'Erdos1160.smallPrimeBothNonnormalBound_of_prime_kernel_weights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.smallPrimeBothNonnormalBound_of_prime_kernel_weights
