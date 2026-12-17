module

public import Erdos1160.CumulativeElevenSolvableChiefFactorCounts
public import Erdos1160.JointFiniteSeedAfter1080

import all Erdos1160.CumulativeElevenResidualBudget
import all Erdos1160.CumulativeElevenUpperHalfRegular
import Mathlib.Tactic.FinCases

/-!
# The outstanding orders in the eleventh upper half

Cover the full interval in bounded blocks. In each block, check the
already counted orders before searching for a normal prime Sylow.
-/

@[expose] public section

open Finset

namespace Erdos1160

private def ElevenCovered (n : ℕ) : Prop :=
  n = 1024 ∨ n = 1536 ∨ n = 1080 ∨ n ∈ countedOrders ∨
    n ∈ ({1600, 1728} : Finset ℕ) ∨ n ∈ ({1344, 1920} : Finset ℕ) ∨
    n ∈ ({1092, 1120, 1456, 1568, 2000} : Finset ℕ) ∨
    n ∈ finiteSeedCountedElevenOrders ∨ n ∈ refinedElevenSolvableOrders ∨
    (upperPrime n).isNone = false

private noncomputable instance (n : ℕ) : Decidable (ElevenCovered n) := by
  unfold ElevenCovered
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem elevenCoveredBlock00 : ∀ i : Fin 32, ElevenCovered (1024 + (i : ℕ)) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem elevenCoveredBlock01 : ∀ i : Fin 32, ElevenCovered (1056 + (i : ℕ)) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem elevenCoveredBlock02 : ∀ i : Fin 32, ElevenCovered (1088 + (i : ℕ)) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem elevenCoveredBlock03 : ∀ i : Fin 32, ElevenCovered (1120 + (i : ℕ)) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem elevenCoveredBlock04 : ∀ i : Fin 32, ElevenCovered (1152 + (i : ℕ)) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem elevenCoveredBlock05 : ∀ i : Fin 32, ElevenCovered (1184 + (i : ℕ)) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem elevenCoveredBlock06 : ∀ i : Fin 32, ElevenCovered (1216 + (i : ℕ)) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem elevenCoveredBlock07 : ∀ i : Fin 32, ElevenCovered (1248 + (i : ℕ)) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem elevenCoveredBlock08 : ∀ i : Fin 32, ElevenCovered (1280 + (i : ℕ)) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem elevenCoveredBlock09 : ∀ i : Fin 32, ElevenCovered (1312 + (i : ℕ)) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem elevenCoveredBlock10 : ∀ i : Fin 32, ElevenCovered (1344 + (i : ℕ)) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem elevenCoveredBlock11 : ∀ i : Fin 32, ElevenCovered (1376 + (i : ℕ)) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem elevenCoveredBlock12 : ∀ i : Fin 32, ElevenCovered (1408 + (i : ℕ)) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem elevenCoveredBlock13 : ∀ i : Fin 32, ElevenCovered (1440 + (i : ℕ)) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem elevenCoveredBlock14 : ∀ i : Fin 32, ElevenCovered (1472 + (i : ℕ)) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem elevenCoveredBlock15 : ∀ i : Fin 32, ElevenCovered (1504 + (i : ℕ)) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem elevenCoveredBlock16 : ∀ i : Fin 32, ElevenCovered (1536 + (i : ℕ)) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem elevenCoveredBlock17 : ∀ i : Fin 32, ElevenCovered (1568 + (i : ℕ)) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem elevenCoveredBlock18 : ∀ i : Fin 32, ElevenCovered (1600 + (i : ℕ)) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem elevenCoveredBlock19 : ∀ i : Fin 32, ElevenCovered (1632 + (i : ℕ)) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem elevenCoveredBlock20 : ∀ i : Fin 32, ElevenCovered (1664 + (i : ℕ)) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem elevenCoveredBlock21 : ∀ i : Fin 32, ElevenCovered (1696 + (i : ℕ)) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem elevenCoveredBlock22 : ∀ i : Fin 32, ElevenCovered (1728 + (i : ℕ)) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem elevenCoveredBlock23 : ∀ i : Fin 32, ElevenCovered (1760 + (i : ℕ)) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem elevenCoveredBlock24 : ∀ i : Fin 32, ElevenCovered (1792 + (i : ℕ)) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem elevenCoveredBlock25 : ∀ i : Fin 32, ElevenCovered (1824 + (i : ℕ)) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem elevenCoveredBlock26 : ∀ i : Fin 32, ElevenCovered (1856 + (i : ℕ)) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem elevenCoveredBlock27 : ∀ i : Fin 32, ElevenCovered (1888 + (i : ℕ)) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem elevenCoveredBlock28 : ∀ i : Fin 32, ElevenCovered (1920 + (i : ℕ)) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem elevenCoveredBlock29 : ∀ i : Fin 32, ElevenCovered (1952 + (i : ℕ)) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem elevenCoveredBlock30 : ∀ i : Fin 32, ElevenCovered (1984 + (i : ℕ)) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem elevenCoveredBlock31 : ∀ i : Fin 32, ElevenCovered (2016 + (i : ℕ)) := by
  decide +kernel

private theorem elevenCoveredBlock (q i : Fin 32) :
    ElevenCovered (1024 + 32 * (q : ℕ) + (i : ℕ)) := by
  fin_cases q
  · exact elevenCoveredBlock00 i
  · exact elevenCoveredBlock01 i
  · exact elevenCoveredBlock02 i
  · exact elevenCoveredBlock03 i
  · exact elevenCoveredBlock04 i
  · exact elevenCoveredBlock05 i
  · exact elevenCoveredBlock06 i
  · exact elevenCoveredBlock07 i
  · exact elevenCoveredBlock08 i
  · exact elevenCoveredBlock09 i
  · exact elevenCoveredBlock10 i
  · exact elevenCoveredBlock11 i
  · exact elevenCoveredBlock12 i
  · exact elevenCoveredBlock13 i
  · exact elevenCoveredBlock14 i
  · exact elevenCoveredBlock15 i
  · exact elevenCoveredBlock16 i
  · exact elevenCoveredBlock17 i
  · exact elevenCoveredBlock18 i
  · exact elevenCoveredBlock19 i
  · exact elevenCoveredBlock20 i
  · exact elevenCoveredBlock21 i
  · exact elevenCoveredBlock22 i
  · exact elevenCoveredBlock23 i
  · exact elevenCoveredBlock24 i
  · exact elevenCoveredBlock25 i
  · exact elevenCoveredBlock26 i
  · exact elevenCoveredBlock27 i
  · exact elevenCoveredBlock28 i
  · exact elevenCoveredBlock29 i
  · exact elevenCoveredBlock30 i
  · exact elevenCoveredBlock31 i

set_option maxRecDepth 8192 in
/-- Each remaining seed order appears in the refined solvable subtotal. -/
theorem finiteSeedElevenAfter1080Orders_subset_refinedElevenSolvableOrders :
    finiteSeedElevenAfter1080Orders ⊆ refinedElevenSolvableOrders := by
  intro n hn
  simp only [finiteSeedElevenAfter1080Orders, finiteSeedElevenOrders,
    cumulativeElevenRemainingOrders, cumulativeElevenOutstandingWithoutFourMixedOrders,
    cumulativeElevenOutstandingWithout1600And1728, cumulativeElevenOutstandingOrders,
    cumulativeElevenResidualOrders, mem_sdiff, mem_filter, mem_erase, mem_Ico] at hn
  have hlo : 1025 ≤ n := by tauto
  have hhi : n < 2048 := by tauto
  have hnone : (upperPrime n).isNone = true := by tauto
  let q : Fin 32 := ⟨(n - 1024) / 32, by omega⟩
  let i : Fin 32 := ⟨(n - 1024) % 32, Nat.mod_lt _ (by decide)⟩
  have heq : 1024 + 32 * (q : ℕ) + (i : ℕ) = n := by
    dsimp only [q, i]
    have h := Nat.mod_add_div (n - 1024) 32
    omega
  have hc := elevenCoveredBlock q i
  rw [heq] at hc
  unfold ElevenCovered at hc
  rcases hc with h | h | h | h | h | h | h | h | h | h
  · omega
  all_goals first | assumption | tauto | (rw [hnone] at h; contradiction)

end Erdos1160

/-- info: 'Erdos1160.finiteSeedElevenAfter1080Orders_subset_refinedElevenSolvableOrders' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.finiteSeedElevenAfter1080Orders_subset_refinedElevenSolvableOrders
