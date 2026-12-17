module

public import Erdos1160.OrderSixteenCocycleData
import Mathlib.Tactic.FinCases

/-!
# Operations on order-sixteen cocycle codes

The packed basis allows addition on assignment masks and evaluation on the
individual free-coordinate assignments.
-/

@[expose] public section

namespace Erdos1160

/-- Packed cocycle evaluation preserves binary addition of assignments. -/
theorem orderSixteenCocycleCode_xor (i : Fin 14) (a b : ℕ) :
    orderSixteenCocycleCode i (a ^^^ b) =
      orderSixteenCocycleCode i a ^^^ orderSixteenCocycleCode i b :=
  BinaryPivot.Data.code_xor ⟨orderSixteenCocycleBasisData i, #[]⟩ a b

/-- The zero assignment encodes the zero cocycle. -/
theorem orderSixteenCocycleCode_zero (i : Fin 14) :
    orderSixteenCocycleCode i 0 = 0 := by
  fin_cases i <;> decide +kernel

/-- A single nonzero free entry encodes its corresponding basis cocycle. -/
theorem orderSixteenCocycleCode_two_pow (i : Fin 14) (j : Fin (orderSixteenCocycleRank i)) :
    orderSixteenCocycleCode i (2 ^ j.val) = orderSixteenCocycleBasis i j := by
  have h : ∀ (i : Fin 14) (j : Fin (orderSixteenCocycleRank i)),
      orderSixteenCocycleCode i (2 ^ j.val) = orderSixteenCocycleBasis i j := by
    decide +kernel
  exact h i j

end Erdos1160
