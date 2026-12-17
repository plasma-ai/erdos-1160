module

public import Erdos1160.OrderSixteenQuaternaryTransport
import all Erdos1160.OrderSixteenBinaryCharacters
import Mathlib.Tactic.FinCases

/-!
# Quaternary characters of order-sixteen groups

Values on the chosen generator words determine each character. A finite
certificate checks the possible values against a representative list and
records the automorphism words implementing the changes of coordinates.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

/-- The underlying order-sixteen table of each quaternary representative. -/
def orderSixteenQuaternaryBase : Fin 9 → Fin 14 :=
  ![0, 0, 1, 2, 3, 3, 4, 5, 6]

/-- The quaternary character attached to a representative. -/
def orderSixteenQuaternaryValue (j : Fin 9) (a : Fin 16) : ZMod 4 :=
  let codes : Fin 9 → ℕ :=
    ![0xe4e4e4e4, 0x4e4ee4e4, 0xe4e4e4e4, 0xe4e4e4e4, 0xe4e4e4e4, 0x4ee44ee4,
      0xe4e4e4e4, 0xe4e4e4e4, 0xffaa5500]
  (((codes j >>> (2 * a.val)) &&& 3 : ℕ) : ZMod 4)

private def requiredRelations : Fin 14 → List (Fin 16 × Fin 16) :=
  ![
    [(8, 8)],
    [],
    [(4, 4), (8, 8)],
    [(1, 8)],
    [(1, 12)],
    [(4, 4)],
    [],
    [(1, 1), (2, 2), (4, 4), (8, 8)],
    [(1, 1), (1, 10), (4, 4)],
    [(1, 7), (2, 2), (4, 4)],
    [(1, 7), (2, 2), (4, 4)],
    [(1, 3), (1, 6)],
    [(1, 5), (1, 9)],
    [(1, 3), (1, 5)]
  ]

private def witnessWords : Fin 14 → List (Fin 9 × List ℕ) :=
  ![
    [(0, []), (0, [1]), (1, []), (1, [1])],
    [(2, []), (2, [0])],
    [(3, []), (3, [0]), (3, [2]), (3, [0, 2]), (3, [4]), (3, [0, 4]), (3, [2, 4]), (3, [0, 2, 4])],
    [(4, []), (4, [1]), (5, []), (5, [1])],
    [(6, []), (6, [0]), (6, [2]), (6, [0, 2])],
    [(7, []), (7, [0]), (7, [2]), (7, [0, 2])],
    [(8, []), (8, [1]), (8, [3]), (8, [3, 0]), (8, [3, 0, 0]), (8, [3, 0, 1]), (8, [3, 0, 0, 3]), (8, [1, 3, 0, 0, 3]), (8, [1, 3]), (8, [3, 0, 2]), (8, [1, 3, 0, 0]), (8, [1, 3, 0])],
    [],
    [],
    [],
    [],
    [],
    [],
    []
  ]

private noncomputable def quaternaryWordCharacter (i : Fin 14) (values : Fin 4 → ZMod 4)
    (a : Fin 16) : ZMod 4 :=
  ((orderSixteenGaugeWords i a).map fun x => values (letterIndex i x)).sum

private theorem quaternary_character_eq_wordCharacter (i : Fin 14) (f : Fin 16 → ZMod 4)
    (h0 : f 0 = 0) (hf : ∀ a b, f (orderSixteenCocycleParentMul i a b) = f a + f b)
    (a : Fin 16) : f a = quaternaryWordCharacter i (f ∘ generatorAt i) a := by
  have hword (xs : List (Fin 16)) :
      f (xs.foldr (orderSixteenCocycleParentMul i) 0) = (xs.map f).sum := by
    induction xs with
    | nil => exact h0
    | cons x xs ih =>
      change f (orderSixteenCocycleParentMul i x (xs.foldr (orderSixteenCocycleParentMul i) 0)) =
        f x + (xs.map f).sum
      exact (hf x (xs.foldr (orderSixteenCocycleParentMul i) 0)).trans (congrArg (f x + ·) ih)
  calc
    f a = f ((orderSixteenGaugeWords i a).foldr (orderSixteenCocycleParentMul i) 0) := by
      rw [product_orderSixteenGaugeWords]
    _ = ((orderSixteenGaugeWords i a).map f).sum := hword _
    _ = quaternaryWordCharacter i (f ∘ generatorAt i) a := by
      unfold quaternaryWordCharacter
      congr 1
      apply List.map_congr_left
      intro x hx
      simp only [Function.comp_apply, recover_letter i a x hx]

private def QuaternaryChartCheck (i : Fin 14) (values : Fin 4 → ZMod 4) : Prop :=
  let f := quaternaryWordCharacter i values
  (∀ j, generatorAt i j = 0 → values j = 0) →
  (∀ p : Fin (requiredRelations i).length,
    let (a, b) := (requiredRelations i).get p
    f (orderSixteenCocycleParentMul i a b) = f a + f b) →
  (∃ a, f a = 1 ∨ f a = 3) →
  ∃ k : Fin (witnessWords i).length,
    let (r, w) := (witnessWords i).get k
    orderSixteenQuaternaryBase r = i ∧
      ∀ a, orderSixteenQuaternaryValue r (orderSixteenQuaternaryWordPerm i w a) = f a

private noncomputable instance (i : Fin 14) (values : Fin 4 → ZMod 4) :
    Decidable (QuaternaryChartCheck i values) := by
  unfold QuaternaryChartCheck
  dsimp only
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem quaternary_chart_check (i : Fin 14) :
    ∀ a b c d : ZMod 4, QuaternaryChartCheck i ![a, b, c, d] := by
  fin_cases i <;> decide +kernel

private theorem exists_order16_quaternary_code (i : Fin 14) (f : Fin 16 → ZMod 4)
    (h0 : f 0 = 0) (hf : ∀ a b, f (orderSixteenCocycleParentMul i a b) = f a + f b)
    (hχ : ∃ a, f a = 1 ∨ f a = 3) :
    ∃ (j : Fin 9) (w : List ℕ), orderSixteenQuaternaryBase j = i ∧
      ∀ a, orderSixteenQuaternaryValue j (orderSixteenQuaternaryWordPerm i w a) = f a := by
  let values := f ∘ generatorAt i
  have hword : f = quaternaryWordCharacter i values :=
    funext (quaternary_character_eq_wordCharacter i f h0 hf)
  have hvalues : values = ![values 0, values 1, values 2, values 3] := by
    funext j
    fin_cases j <;> rfl
  have hcheck : QuaternaryChartCheck i values := by
    rw [hvalues]
    exact quaternary_chart_check i (values 0) (values 1) (values 2) (values 3)
  have hp (j : Fin 4) (hj : generatorAt i j = 0) : values j = 0 := by
    change f (generatorAt i j) = 0
    rw [hj, h0]
  obtain ⟨k, hk⟩ := hcheck hp (fun p => by
    let (a, b) := (requiredRelations i).get p
    simpa only [← hword] using hf a b) (hword ▸ hχ)
  exact ⟨((witnessWords i).get k).1, ((witnessWords i).get k).2, hk.1,
    fun a => (hk.2 a).trans (congrFun hword a).symm⟩

/-- Every representative sends the identity to zero. -/
theorem orderSixteenQuaternaryValue_zero (j : Fin 9) : orderSixteenQuaternaryValue j 0 = 0 := by
  fin_cases j <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- Every representative preserves multiplication. -/
theorem orderSixteenQuaternaryValue_mul (j : Fin 9) :
    ∀ a b, orderSixteenQuaternaryValue j
      (orderSixteenCocycleParentMul (orderSixteenQuaternaryBase j) a b) =
        orderSixteenQuaternaryValue j a + orderSixteenQuaternaryValue j b := by
  fin_cases j <;> decide +kernel

/-- The group index of a quaternary representative. -/
def orderSixteenQuaternaryGroupId : Fin 9 → Fin 42 :=
  orderSixteenQuaternaryGroupIdOfCodes orderSixteenQuaternaryBase

/-- The character on the group attached to a quaternary representative. -/
def orderSixteenQuaternaryCharacter (j : Fin 9) :
    OrderSixteenMarkedRep (orderSixteenQuaternaryGroupId j) →* Multiplicative (ZMod 4) :=
  orderSixteenQuaternaryCharacterOfCodes orderSixteenQuaternaryBase orderSixteenQuaternaryValue
    orderSixteenQuaternaryValue_zero orderSixteenQuaternaryValue_mul j

/-- Nine marked representatives cover actions onto the group of order four. -/
theorem order_sixteen_onto_quaternary_marked_cover (P : Type) [Group P] [Finite P]
    (hP : Nat.card P = 16) (χ : P →* Multiplicative (ZMod 4))
    (hχ : ∃ x, (χ x).toAdd = 1 ∨ (χ x).toAdd = 3) :
    ∃ j : Fin 9, ∃ e : P ≃* OrderSixteenMarkedRep (orderSixteenQuaternaryGroupId j),
      ∀ x, orderSixteenQuaternaryCharacter j (e x) = χ x :=
  order_sixteen_onto_quaternary_marked_cover_of_codes
    orderSixteenQuaternaryBase orderSixteenQuaternaryValue
    orderSixteenQuaternaryValue_zero orderSixteenQuaternaryValue_mul
    exists_order16_quaternary_code P hP χ hχ

end Erdos1160

/-- info: 'Erdos1160.order_sixteen_onto_quaternary_marked_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order_sixteen_onto_quaternary_marked_cover
