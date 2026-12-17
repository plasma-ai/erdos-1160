module

public import Erdos1160.Definitions
public import Erdos1160.HornTable
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.GroupTheory.Solvable

/-!
# Named inputs to the reduction

The definitions below name propositions used as hypotheses by the Lean
reductions, so every use of an input is visible in a theorem statement.

Lean proves `HigmanLowerBound M` for every `M ≥ 7` (`higmanLowerBound`) and
`FiniteCumulative 15`, the strict cumulative comparison at exponents `11`
through `14` (`finiteCumulative_fifteen`). At the cutoff `M = 331` and the
constants that the written proof uses, every proposition below except
`HigmanLowerBound` is a hypothesis that Lean does not prove. Lean proves some of
the tail bounds only from much larger cutoffs, for example
`PowerUpperBound 25018 9` (`powerUpperBound_finite_6144_endpoint`).

The effective tail starts at an exponent `M`. The written proof uses
`M = 331`, but the reduction theorems accept any cutoff, so a lower cutoff
needs no change to the Lean assembly.
-/

@[expose] public section

open Finset

namespace Erdos1160

/-! ## Exponents up to ten -/

/-- Horn's table gives the exact number of groups of every order up to `1024`. -/
def HornCounts : Prop :=
  ∀ n, 1 ≤ n → n ≤ 1024 → g n = hornCount n

/-! ## The finite range -/

/-- The pointwise comparison at every exponent from `11` to `M - 1`. -/
def FinitePointwise (M : ℕ) : Prop :=
  ∀ m, 11 ≤ m → m < M → ∀ n, 1 ≤ n → n < 2 ^ m → g n ≤ g (2 ^ m)

/-- The strict cumulative comparison at every exponent from `11` to `M - 1`. -/
def FiniteCumulative (M : ℕ) : Prop :=
  ∀ m, 11 ≤ m → m < M → ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m)

/-! ## The effective tail: orders with nontrivial odd part -/

/-- For every `m ≥ M`, among orders `1 ≤ n < 2^m`, groups of order `2^a * 3` number at most
`g(2^m)/8`. -/
def OddPartThreeBound (M : ℕ) : Prop :=
  ∀ m, M ≤ m → 8 * ∑ n ∈ Ico 1 (2 ^ m) with oddPart n = 3, g n ≤ g (2 ^ m)

/-- For every `m ≥ M`, among orders `1 ≤ n < 2^m`, groups whose order has odd part `5`, `7`, `11`
or `13` number at most `g(2^m)/8`. -/
def SmallPrimeOddPartBound (M : ℕ) : Prop :=
  ∀ m, M ≤ m → 8 * ∑ n ∈ Ico 1 (2 ^ m) with oddPart n ∈ ({5, 7, 11, 13} : Finset ℕ), g n ≤
    g (2 ^ m)

/-- For every `m ≥ M`, among orders `1 ≤ n < 2^m`, solvable groups whose order has odd part `9`
or `15` number at most `g(2^m)/8`. -/
def SolvableNineFifteenBound (M : ℕ) : Prop :=
  ∀ m, M ≤ m → 8 * ∑ n ∈ Ico 1 (2 ^ m) with oddPart n ∈ ({9, 15} : Finset ℕ),
    gWith (fun G => Group.IsSolvable G) n ≤ g (2 ^ m)

/-- For every `m ≥ M`, among orders `1 ≤ n < 2^m`, nonsolvable groups whose order has odd part
`9` or `15` number at most `g(2^m)/4`. By Burnside's theorem there are none of odd part `9`. -/
def NonsolvableNineFifteenBound (M : ℕ) : Prop :=
  ∀ m, M ≤ m → 4 * ∑ n ∈ Ico 1 (2 ^ m) with oddPart n ∈ ({9, 15} : Finset ℕ),
    gWith (fun G => ¬ Group.IsSolvable G) n ≤ g (2 ^ m)

/-- For every `m ≥ M`, among orders `1 ≤ n < 2^m`, groups whose order has odd part at least `17`
number at most `g(2^m)/4`. -/
def LargeOddPartBound (M : ℕ) : Prop :=
  ∀ m, M ≤ m → 4 * ∑ n ∈ Ico 1 (2 ^ m) with 17 ≤ oddPart n, g n ≤ g (2 ^ m)

/-- The five bounds for orders with nontrivial odd part. -/
structure OddPartBounds (M : ℕ) : Prop where
  three : OddPartThreeBound M
  smallPrime : SmallPrimeOddPartBound M
  solvable : SolvableNineFifteenBound M
  nonsolvable : NonsolvableNineFifteenBound M
  large : LargeOddPartBound M

/-! ## The effective tail: powers of two -/

/-- The exponent `2n³/27 - 4n²/9 + 2n/9 - 2` in the Higman lower bound. -/
noncomputable def higmanExponent (n : ℕ) : ℝ :=
  2 / 27 * n ^ 3 - 4 / 9 * n ^ 2 + 2 / 9 * n - 2

/-- Higman's construction gives at least `2^J(n)` groups of order `2^n`. -/
def HigmanLowerBound (M : ℕ) : Prop :=
  ∀ n, M ≤ n → (2 : ℝ) ^ higmanExponent n ≤ g (2 ^ n)

/-- An effective upper bound `g(2^n) ≤ C * 2^(J(n+1) - n)` for the groups of order `2^n`. The
written proof takes `C = 5`. -/
def PowerUpperBound (M C : ℕ) : Prop :=
  ∀ n, M ≤ n + 1 → (g (2 ^ n) : ℝ) ≤ C * (2 : ℝ) ^ (higmanExponent (n + 1) - n)

/-- The nonabelian part of the upper bound: at most `C * 2^(J(n+1) - n)` nonabelian groups of
order `2^n`. The written proof gives `C = 4`, one for each of strict nonsaturation, saturation
with the binary endpoint (or low rank), trivial third lower central subgroup, and positive
third lower central subgroup. Lean proves the abelian part. -/
def NonabelianPowerBound (M C : ℕ) : Prop :=
  ∀ n, M ≤ n + 1 →
    (gWith (fun G => ¬ IsAbelian G) (2 ^ n) : ℝ) ≤ C * (2 : ℝ) ^ (higmanExponent (n + 1) - n)

end Erdos1160
