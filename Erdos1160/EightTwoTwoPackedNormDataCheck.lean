module

public import Erdos1160.EightTwoTwoPackedActionProfiles
import Mathlib.Tactic.FinCases

/-!
# Cardinalities in the packed square and swap norm coordinates
-/

@[expose] public section

namespace Erdos1160

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem eightTwoTwo_top_norm_kernel :
    ∀ (a : Fin 16) (x : Fin 32), (eightTwoTwoTopNormKernels[a.val]!).testBit x.val =
      decide (eightTwoTwoPackedNorm false a.val x.val = 0) := by
  intro a
  fin_cases a <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem eightTwoTwo_shear_norm_kernel :
    ∀ (a : Fin 32) (x : Fin 32), (eightTwoTwoShearNormKernels[a.val]!).testBit x.val =
      decide (eightTwoTwoPackedNorm true a.val x.val = 0) := by
  intro a
  fin_cases a <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem eightTwoTwo_top_square_card :
    ∀ a : Fin 16, eightTwoTwoPackedSquareCard false a.val = eightTwoTwoTopSquareCaps[a.val]! := by
  intro a
  fin_cases a <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem eightTwoTwo_shear_square_card :
    ∀ a : Fin 32, eightTwoTwoPackedSquareCard true a.val = eightTwoTwoShearSquareCaps[a.val]! := by
  intro a
  fin_cases a <;> decide +kernel

end Erdos1160
