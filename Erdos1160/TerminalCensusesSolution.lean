module

public import Erdos1160.SmallSolvableCentralizerSolution
public import Erdos1160.OddRadicalGrowingQuotientTail
public import Erdos1160.DirectGrowingTerminalCensus
import all Erdos1160.EdgeOddCentralizerSolution
import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Order.Filter.Finite

/-! # Combining the verified terminal counts in the moving odd-part tail -/

@[expose] public section

open Filter Finset

namespace Erdos1160

/-- The known terminal censuses cover these classes for any finite list of quotient types. -/
def CoveredByTerminalCensuses {k : ℕ} (L : Fin k → FiniteGrp.{0}) (m n : ℕ) (G : FiniteGrp.{0}) : Prop :=
  SmallCubicCentralizerEdgeClass m n G ∨ DirectGrowingTerminalEdgeClass m n G ∨
    OddRadicalGrowingEdgeClass m n G ∨ ∃ i : Fin k, OddRadicalFixedEdgeClass (L i) m n G

private def terminalCensusFamily {k : ℕ} (L : Fin k → FiniteGrp.{0}) :
    Option (Option (Option (Fin k))) → ℕ → ℕ → FiniteGrp.{0} → Prop
  | none => SmallCubicCentralizerEdgeClass
  | some none => DirectGrowingTerminalEdgeClass
  | some (some none) => OddRadicalGrowingEdgeClass
  | some (some (some i)) => OddRadicalFixedEdgeClass (L i)

private theorem eventually_mul_sum_terminalCensusFamily_le {k M C : ℕ}
    (L : Fin k → FiniteGrp.{0}) (hpower : PowerUpperBound M C)
    (b : ℕ → ℕ) (hb : Tendsto b atTop atTop) (A : ℕ) (i : Option (Option (Option (Fin k)))) :
    ∀ᶠ m : ℕ in atTop, A * (∑ n ∈ (Ico 1 (2 ^ m)).filter (fun n => b m < oddPart n),
      gWith (terminalCensusFamily L i m n) n) ≤ g (2 ^ m) := by
  cases i with
  | none => exact eventually_mul_sum_smallCubicCentralizerEdge_le hpower b hb A
  | some i =>
    cases i with
    | none =>
      filter_upwards [eventually_mul_sum_directGrowingTerminalEdge_le hpower A] with m hm
      exact (Nat.mul_le_mul_left A (sum_le_sum_of_subset (filter_subset _ _))).trans hm
    | some i =>
      cases i with
      | none => exact eventually_mul_sum_oddRadicalGrowingEdge_le hpower b hb A
      | some i => exact eventually_mul_sum_oddRadicalFixedEdge_le (L i) hpower b hb A

/-- Every fixed multiple of the combined classes fits the moving odd-part allowance. -/
theorem eventually_mul_sum_coveredByTerminalCensuses_le {k M C : ℕ}
    (L : Fin k → FiniteGrp.{0}) (hpower : PowerUpperBound M C)
    (b : ℕ → ℕ) (hb : Tendsto b atTop atTop) (A : ℕ) :
    ∀ᶠ m : ℕ in atTop, A * (∑ n ∈ (Ico 1 (2 ^ m)).filter (fun n => b m < oddPart n),
      gWith (CoveredByTerminalCensuses L m n) n) ≤ g (2 ^ m) := by
  classical
  let d := k + 3
  filter_upwards [eventually_all.mpr (fun i =>
    eventually_mul_sum_terminalCensusFamily_le L hpower b hb (d * A) i)] with m hm
  let S := (Ico 1 (2 ^ m)).filter (fun n => b m < oddPart n)
  let f (i : Option (Option (Option (Fin k)))) (n : ℕ) := gWith (terminalCensusFamily L i m n) n
  have hrow (n : ℕ) : gWith (CoveredByTerminalCensuses L m n) n ≤ ∑ i, f i n := by
    apply Higman.gWith_le_sum_of_order_cover
    intro G _ hG
    rcases hG with hG | hG | hG | ⟨i, hG⟩
    · exact ⟨none, hG⟩
    · exact ⟨some none, hG⟩
    · exact ⟨some (some none), hG⟩
    · exact ⟨some (some (some i)), hG⟩
  have hcover : (∑ n ∈ S, gWith (CoveredByTerminalCensuses L m n) n) ≤ ∑ i, ∑ n ∈ S, f i n := by
    calc
      _ ≤ ∑ n ∈ S, ∑ i, f i n := sum_le_sum (fun n _ => hrow n)
      _ = _ := sum_comm
  apply Nat.le_of_mul_le_mul_left (c := d) _ (by dsimp [d]; omega)
  calc
    _ = (d * A) * ∑ n ∈ S, gWith (CoveredByTerminalCensuses L m n) n := (Nat.mul_assoc ..).symm
    _ ≤ (d * A) * ∑ i, ∑ n ∈ S, f i n := Nat.mul_le_mul_left _ hcover
    _ = ∑ i, (d * A) * ∑ n ∈ S, f i n := mul_sum ..
    _ ≤ ∑ _ : Option (Option (Option (Fin k))), g (2 ^ m) := sum_le_sum (fun i _ => hm i)
    _ = d * g (2 ^ m) := by simp [d, Nat.add_assoc]

/-- The remaining count after the combined terminal censuses on the actual moving cutoff. -/
abbrev MovingNonsolvableOutsideTerminalCensusesAt {k : ℕ} (L : Fin k → FiniteGrp.{0}) :=
  MovingNonsolvableOutsideSmallCentralizerAt (CoveredByTerminalCensuses L)

/-- The weighted count outside these terminal families suffices for the eventual comparison. -/
theorem exists_odd_part_cutoff_after_terminal_censuses {k : ℕ} (L : Fin k → FiniteGrp.{0}) :
    ∃ b : ℕ → ℕ, Tendsto b atTop atTop ∧ ∀ (a : ℕ → ℕ → ℕ) (Q K : ℕ),
      (∀ᶠ m : ℕ in atTop, MovingNonsolvableOutsideTerminalCensusesAt L b (a m) Q K m) →
        ∀ᶠ m : ℕ in atTop, ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) :=
  exists_odd_part_cutoff_after_centralizer_class (CoveredByTerminalCensuses L)
    (eventually_mul_sum_coveredByTerminalCensuses_le L powerUpperBound_effective)

end Erdos1160

/-- info: 'Erdos1160.exists_odd_part_cutoff_after_terminal_censuses' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_odd_part_cutoff_after_terminal_censuses
