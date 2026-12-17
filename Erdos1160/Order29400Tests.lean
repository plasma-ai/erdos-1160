module

public import Erdos1160.ComplementTest
public import Erdos1160.SingleMoments

/-! # Character searches at order 29400 -/

@[expose] public section

open Finset Subgroup Erdos1160.CharacterRows

namespace Erdos1160.Order29400

set_option maxRecDepth 8192
set_option maxHeartbeats 9000000

def choices : Finset ℕ := {1, 4, 7, 10, 25, 28, 49, 70, 100}

theorem fusion : FullFusion 29400 3 9800 choices := by decide +kernel

theorem complements : ∀ c ∈ choices, c ≠ 1 → complementTest 29400 3 c = true →
    c = 7 ∨ c = 28 := by decide +kernel

theorem self :
    degreeSearch 29400 3 2 (fun _ => true) (degreePairs (degreeTable 29400) 3 2)
      2 0 2 (-1) [] = false := by decide +kernel

end Erdos1160.Order29400
