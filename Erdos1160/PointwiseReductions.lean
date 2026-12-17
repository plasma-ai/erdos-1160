module

public import Erdos1160.Definitions
public import Erdos1160.Hypotheses
public import Erdos1160.PointwiseEight
public import Erdos1160.Reduction
public import Erdos1160.SmallExponents

/-!
# Conditional reductions of the pointwise comparison

Each theorem below derives `g n ≤ g (2^m)` for all natural `n` and `m` with `1 ≤ n ≤ 2^m` from
hypotheses: the strict cumulative comparison at every exponent from `7`, or Horn's counts up to
`1024` with a finite pointwise comparison and the five odd-part bounds. The reduction to the
sections of the written proof that Lean does not check, `erdos_1160_of_written_proof`, is in
`Solution.lean`.
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- The cumulative comparison from exponent seven implies the unrestricted pointwise one. -/
theorem erdos_1160_of_sum_from_seven
    (h : ∀ m, 7 ≤ m → ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m)) :
    ∀ n m : ℕ, 0 < n → n ≤ 2 ^ m → g n ≤ g (2 ^ m) := by
  intro n m hn hnm
  by_cases hm : m ≤ 8
  · exact pointwise_le_eight hn hnm hm
  rcases hnm.lt_or_eq with hlt | rfl
  · have hmem : n ∈ Ico 1 (2 ^ m) := mem_Ico.2 ⟨hn, hlt⟩
    have hsingle := single_le_sum (f := g) (fun _ _ => Nat.zero_le _) hmem
    exact (hsingle.trans_lt (h m (by omega))).le
  · exact le_rfl

/-- The pointwise comparison follows from Horn's counts up to `1024`, the finite comparison from `m = 11` to `m = M - 1`, and the
five bounds for orders with nontrivial odd part from `m = M`. -/
theorem erdos_1160_of_inputs (M : ℕ) (hhorn : HornCounts) (hfinite : FinitePointwise M)
    (hodd : OddPartBounds M) :
    ∀ n m : ℕ, 0 < n → n ≤ 2 ^ m → g n ≤ g (2 ^ m) := by
  intro n m hn hnm
  by_cases h10 : m ≤ 10
  · exact pointwise_of_horn hhorn h10 hn hnm
  by_cases hM : m < M
  · rcases hnm.lt_or_eq with hlt | heq
    · exact hfinite m (by omega) hM n hn hlt
    · rw [heq]
  · exact pointwise_tail hodd (by omega) hn hnm

end Erdos1160
