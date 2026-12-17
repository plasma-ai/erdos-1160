module

public import Erdos1160.CentralTwoCoordinates
public import Erdos1160.OrderSixteenMarkedWitnesses

/-!
# The forty-two marked order-sixteen models

A binary action that factors through the order-eight quotient is preserved by
the checked equivalence to the representative.
-/

@[expose] public section

namespace Erdos1160

/-- Every listed central extension and binary action of its quotient is isomorphic
to a marked representative, with the binary action preserved. -/
theorem order_sixteen_marked_models (i : Fin 5) (χ : Fin 8 → ZMod 2)
    (hχ : ∀ a b, χ (parentMul i a b) = χ a + χ b)
    (c : Fin 8 → Fin 8 → ZMod 2)
    (hc : ∃ code ∈ cocycleCodes i, ∀ a b, c a b = cocycleBit code a b)
    (hcocycle : letI := orderEightParentGroup i; IsCentralTwoCocycle c) :
    letI := orderEightParentGroup i
    ∃ j : Fin 42,
      ∃ e : @MulEquiv (Fin 8 × ZMod 2) (Fin 16)
        (centralTwoGroup c hcocycle).toMul (orderSixteenRepGroup j).toMul,
        ∀ x, orderSixteenRepCharacter j (e x) = χ x.1 := by
  let := orderEightParentGroup i
  let : Mul (Fin 8 × ZMod 2) := (centralTwoGroup c hcocycle).toMul
  obtain ⟨cCode, hcMem, hcBit⟩ := hc
  obtain ⟨χCode, hχMem, hχBit⟩ := character_code_complete i χ hχ
  obtain ⟨j, e, heMul, heMark⟩ := order_sixteen_witness i hcMem hχMem
  let : Mul (Fin 16) := (orderSixteenRepGroup j).toMul
  have hcod (x : Fin 8 × ZMod 2) :
      orderSixteenCoordinates (orderSixteenCoordinateEquiv x) = x :=
    orderSixteenCoordinateEquiv.left_inv x
  have hmul (x y : Fin 8 × ZMod 2) :
      orderSixteenCoordinateEquiv (x * y) =
        orderSixteenExtensionMul i cCode (orderSixteenCoordinateEquiv x)
          (orderSixteenCoordinateEquiv y) := by
    unfold orderSixteenExtensionMul
    rw [hcod, hcod]
    change orderSixteenCoordinateCode (parentMul i x.1 y.1, x.2 + y.2 + c x.1 y.1) = _
    rw [hcBit]
  refine ⟨j, { orderSixteenCoordinateEquiv.trans e with map_mul' := ?_ }, ?_⟩
  · intro x y
    change e (orderSixteenCoordinateEquiv (x * y)) =
      orderSixteenRepMul j (e (orderSixteenCoordinateEquiv x)) (e (orderSixteenCoordinateEquiv y))
    rw [hmul, heMul]
  · intro x
    change orderSixteenRepCharacter j (e (orderSixteenCoordinateEquiv x)) = χ x.1
    rw [heMark, hcod, hχBit]

/-- info: 'Erdos1160.order_sixteen_marked_models' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms order_sixteen_marked_models

end Erdos1160
