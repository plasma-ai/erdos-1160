module

public import Erdos1160.OrderSixteenBinaryCharacterData
public import Erdos1160.OrderSixteenCocycleData
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Tauto
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Generator codes for order-sixteen lift actions

The word tables extend generator images to candidate automorphisms. A
finite check counts the codes whose squares can be inner automorphisms.
-/

@[expose] public section

namespace Erdos1160

/-- The indices of the chosen generators in an order-sixteen table. -/
abbrev OrderSixteenActionGeneratorIndex (i : Fin 14) := Fin (order16Generators i).length

/-- The table element at a generator index. -/
def orderSixteenActionGenerator (i : Fin 14) (j : OrderSixteenActionGeneratorIndex i) : Fin 16 :=
  (order16Generators i).get j

/-- Recover a generator index from its table label. -/
def orderSixteenActionLetter (i : Fin 14) (a : Fin 16) : OrderSixteenActionGeneratorIndex i :=
  ⟨(order16Generators i).idxOf a % (order16Generators i).length, Nat.mod_lt _
    (by fin_cases i <;> decide)⟩

/-- The spanning-tree word expressed in generator indices. -/
def orderSixteenActionWord (i : Fin 14) (x : Fin 16) : List (OrderSixteenActionGeneratorIndex i) :=
  (orderSixteenGaugeWords i x).map (orderSixteenActionLetter i)

/-- Evaluate the word at a tuple of proposed generator images. -/
def orderSixteenActionEval (i : Fin 14) (values : OrderSixteenActionGeneratorIndex i → Fin 16) (a : Fin 16) : Fin 16 :=
  ((orderSixteenActionWord i a).map values).foldr (orderSixteenCocycleParentMul i) 0

theorem orderSixteenActionEval_generator (i : Fin 14) : ∀ a, orderSixteenActionEval i (orderSixteenActionGenerator i) a = a := by
  fin_cases i <;> decide +kernel

/-- The necessary multiplication and inner-square conditions on a code. -/
def OrderSixteenValidGeneratorCode (i : Fin 14) (v : OrderSixteenActionGeneratorIndex i → Fin 16) : Prop :=
  let f := orderSixteenActionEval i v
  let mul := orderSixteenCocycleParentMul i
  let inv := orderSixteenRepInv (orderSixteenCocycleParentId i)
  (∀ a : Fin 16, a ≠ 0 → f a ≠ 0) ∧
    (∀ j : OrderSixteenActionGeneratorIndex i,
      mul (v j) (v j) = 0 ↔ mul (orderSixteenActionGenerator i j) (orderSixteenActionGenerator i j) = 0) ∧
    (∀ (a : Fin 16) (j : OrderSixteenActionGeneratorIndex i),
      f (mul a (orderSixteenActionGenerator i j)) = mul (f a) (v j)) ∧
    ∃ u : Fin 16, ∀ j : OrderSixteenActionGeneratorIndex i,
      f (v j) = mul (mul u (orderSixteenActionGenerator i j)) (inv u)

instance (i : Fin 14) (v : OrderSixteenActionGeneratorIndex i → Fin 16) :
    Decidable (OrderSixteenValidGeneratorCode i v) := by
  unfold OrderSixteenValidGeneratorCode
  dsimp only
  infer_instance

/-- The verified first-action allowances on the non-elementary kernel tables. -/
def orderSixteenInnerSquareActionCap : Fin 14 → ℕ :=
  ![12, 4, 44, 16, 24, 24, 28, 0, 48, 32, 80, 16, 32, 32]

/-- A generator assignment packed as a base-sixteen integer. -/
abbrev OrderSixteenPackedActionCode (i : Fin 14) := Fin (16 ^ (order16Generators i).length)

/-- The constraints on the unpacked generator assignment. -/
def OrderSixteenValidPackedCode (i : Fin 14) (code : OrderSixteenPackedActionCode i) : Prop :=
  OrderSixteenValidGeneratorCode i (finFunctionFinEquiv.symm code)

instance (i : Fin 14) (code : OrderSixteenPackedActionCode i) : Decidable (OrderSixteenValidPackedCode i code) := by
  unfold OrderSixteenValidPackedCode
  infer_instance

private def passesCodeCheck (i : Fin 14) (code : OrderSixteenPackedActionCode i) : Bool :=
  let v := finFunctionFinEquiv.symm code
  let f := orderSixteenActionEval i v
  let mul := orderSixteenCocycleParentMul i
  let inv := orderSixteenRepInv (orderSixteenCocycleParentId i)
  let gens := List.finRange (order16Generators i).length
  let elems := List.finRange 16
  gens.all (fun j =>
    decide (mul (v j) (v j) = 0 ↔ mul (orderSixteenActionGenerator i j) (orderSixteenActionGenerator i j) = 0)) &&
  elems.all (fun a => decide (a ≠ 0 → f a ≠ 0)) &&
  elems.all (fun a => gens.all (fun j => f (mul a (orderSixteenActionGenerator i j)) == mul (f a) (v j))) &&
  elems.any (fun u => gens.all (fun j => f (v j) == mul (mul u (orderSixteenActionGenerator i j)) (inv u)))

private theorem passesCodeCheck_iff (i : Fin 14) (code : OrderSixteenPackedActionCode i) :
    passesCodeCheck i code = true ↔ OrderSixteenValidPackedCode i code := by
  simp only [passesCodeCheck, OrderSixteenValidPackedCode, OrderSixteenValidGeneratorCode,
    Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_finRange, true_implies, true_and,
    decide_eq_true_eq, beq_iff_eq]
  tauto

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem stored_count_le (i : Fin 14) :
    i ≠ 7 → (List.finRange (16 ^ (order16Generators i).length)).countP (passesCodeCheck i) ≤
      orderSixteenInnerSquareActionCap i := by
  intro hi
  fin_cases i <;> first | exact (hi rfl).elim | decide +kernel

/-- The checked enumeration bounds the generator codes for the thirteen non-elementary tables. -/
theorem orderSixteen_generator_code_cap (i : Fin 14) (hi : i ≠ 7) :
    Fintype.card {v : OrderSixteenPackedActionCode i // OrderSixteenValidPackedCode i v} ≤
      orderSixteenInnerSquareActionCap i := by
  rw [Fintype.card_subtype]
  have hfilter : (Finset.univ.filter (OrderSixteenValidPackedCode i)) =
      ((List.finRange (16 ^ (order16Generators i).length)).toFinset.filter (fun v => passesCodeCheck i v)) := by
    ext x
    simp [passesCodeCheck_iff]
  rw [hfilter, (List.nodup_finRange _).card_eq_countP]
  exact (stored_count_le i hi)

end Erdos1160
