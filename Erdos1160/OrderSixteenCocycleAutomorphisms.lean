module

public import Erdos1160.OrderSixteenCocycleAutomorphismData
public import Erdos1160.OrderSixteenCocycleData
import Mathlib.Tactic.FinCases

/-!
# Checking the order-sixteen cocycle automorphisms

Each listed permutation preserves the quotient multiplication. On each basis
cocycle, its image and correcting cochain satisfy the transport equation.
The character index tracks transport by the same permutation.
-/

@[expose] public section

namespace Erdos1160

theorem order16Aut_inverse_laws (i : Fin 14) :
    ∀ g : Fin (order16AutCount i),
      (∀ a, order16AutInv i g.val (order16AutPerm i g.val a) = a) ∧
        ∀ a, order16AutPerm i g.val (order16AutInv i g.val a) = a := by
  fin_cases i <;> decide +kernel

/-- The checked equivalence of quotient labels from an automorphism row. -/
def order16AutEquiv (i : Fin 14) (g : Fin (order16AutCount i)) : Fin 16 ≃ Fin 16 where
  toFun := order16AutPerm i g.val
  invFun := order16AutInv i g.val
  left_inv := (order16Aut_inverse_laws i g).1
  right_inv := (order16Aut_inverse_laws i g).2

theorem order16AutEquiv_apply (i : Fin 14) (g : Fin (order16AutCount i)) (a : Fin 16) :
    order16AutEquiv i g a = order16AutPerm i g.val a := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- A listed permutation preserves the order-sixteen quotient multiplication. -/
theorem order16Aut_mul (i : Fin 14) :
    ∀ (g : Fin (order16AutCount i)) (a b : Fin 16),
      order16AutPerm i g.val (orderSixteenCocycleParentMul i a b) =
        orderSixteenCocycleParentMul i (order16AutPerm i g.val a) (order16AutPerm i g.val b) := by
  fin_cases i <;> decide +kernel

/-- The action on character indices fixes the index of the trivial character. -/
theorem order16AutCharImage_zero (i : Fin 14) :
    ∀ g : Fin (order16AutCount i), order16AutCharImage i g.val 0 = 0 := by
  fin_cases i <;> decide +kernel

/-- Each target character index belongs to the same list. -/
theorem order16AutCharImage_lt (i : Fin 14) :
    ∀ (g : Fin (order16AutCount i)) (h : Fin (order16CharCount i)),
      order16AutCharImage i g.val h.val < order16CharCount i := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- The target character, pulled back by the listed permutation, equals the source character. -/
theorem order16Aut_char (i : Fin 14) :
    ∀ (g : Fin (order16AutCount i)) (h : Fin (order16CharCount i)) (a : Fin 16),
      order16Char i (order16AutCharImage i g.val h.val) (order16AutPerm i g.val a) =
        order16Char i h.val a := by
  fin_cases i <;> decide +kernel

/-- The image coefficient mask for a basis column fits into the free coordinates. -/
theorem order16AutCocycleImage_lt (i : Fin 14) :
    ∀ (g : Fin (order16AutCount i)) (j : Fin (orderSixteenCocycleRank i)),
      order16AutCocycleImage i g.val j.val < 2 ^ orderSixteenCocycleRank i := by
  fin_cases i <;> decide +kernel

/-- Each correcting cochain vanishes at the identity. -/
theorem order16AutCochain_zero (i : Fin 14) :
    ∀ (g : Fin (order16AutCount i)) (j : Fin (orderSixteenCocycleRank i)),
      order16AutCochain i g.val j.val 0 = 0 := by
  fin_cases i <;> decide +kernel

private def checkColumn (i : Fin 14) (g : Fin (order16AutCount i))
    (j : Fin (orderSixteenCocycleRank i)) : Prop :=
  let α := order16AutPerm i g.val
  let f := orderSixteenCocycleBit (orderSixteenCocycleBasis i j)
  let u := order16AutCochain i g.val j.val
  let target := orderSixteenCocycleCode i (order16AutCocycleImage i g.val j.val)
  ∀ a b, f a b + u (orderSixteenCocycleParentMul i a b) =
    u a + u b + orderSixteenCocycleBit target (α a) (α b)

private instance (i : Fin 14) (g : Fin (order16AutCount i))
    (j : Fin (orderSixteenCocycleRank i)) : Decidable (checkColumn i g j) := by
  unfold checkColumn
  dsimp only
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem check_columns (i : Fin 14) :
    ∀ (g : Fin (order16AutCount i)) (j : Fin (orderSixteenCocycleRank i)), checkColumn i g j := by
  fin_cases i <;> intro g <;> fin_cases g <;> decide +kernel

/-- The checked cochain equation for a listed automorphism and basis column. -/
theorem order16Aut_basis_transport (i : Fin 14) (g : Fin (order16AutCount i))
    (j : Fin (orderSixteenCocycleRank i)) (a b : Fin 16) :
    orderSixteenCocycleBit (orderSixteenCocycleBasis i j) a b +
        order16AutCochain i g.val j.val (orderSixteenCocycleParentMul i a b) =
      order16AutCochain i g.val j.val a + order16AutCochain i g.val j.val b +
        orderSixteenCocycleBit (orderSixteenCocycleCode i (order16AutCocycleImage i g.val j.val))
          (order16AutPerm i g.val a) (order16AutPerm i g.val b) :=
  check_columns i g j a b

end Erdos1160
