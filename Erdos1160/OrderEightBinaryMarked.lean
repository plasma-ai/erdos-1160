module

public import Erdos1160.NormalThreeTwoPowerMarkedCover
public import Erdos1160.OrderEightEncoding
import Erdos1160.OrderEightBinaryCharacters
import Mathlib.Tactic.FinCases

/-!
# Order-eight groups with binary characters

The packed witnesses transport each binary character to one of twelve
representatives. The finite checks verify the permutations, their multiplication
laws, and their action on the characters.
-/

public section

set_option autoImplicit false

namespace Erdos1160

/-- The group table for each marked representative. -/
@[expose]
def orderEightBinaryGroupId : Fin 12 → Fin 5 :=
  ![0, 0, 1, 1, 1, 2, 2, 3, 3, 3, 4, 4]

private def representativeCode : Fin 12 → ℕ :=
  ![0, 170, 0, 90, 170, 0, 60, 0, 90, 240, 0, 90]

private theorem representative_one (j : Fin 12) :
    characterBit (representativeCode j) 0 = 0 := by
  fin_cases j <;> decide +kernel

private theorem representative_mul (j : Fin 12) :
    ∀ a b, characterBit (representativeCode j) (parentMul (orderEightBinaryGroupId j) a b) =
      characterBit (representativeCode j) a + characterBit (representativeCode j) b := by
  fin_cases j <;> decide +kernel

/-- The character on the group attached to a marked representative. -/
def orderEightBinaryCharacter (j : Fin 12) :
    OrderEightParent (orderEightBinaryGroupId j) →* Multiplicative (ZMod 2) where
  toFun a := Multiplicative.ofAdd (characterBit (representativeCode j) a)
  map_one' := congrArg Multiplicative.ofAdd (representative_one j)
  map_mul' a b := congrArg Multiplicative.ofAdd (representative_mul j a b)

-- Each digit of a permutation code is the image of one label, starting with label zero.
private def permutation (code : ℕ) (a : Fin 8) : Fin 8 :=
  Fin.ofNat 8 ((code >>> (4 * a.val)) &&& 15)

-- The rows are in the order of `characterCodes` on each group table.
private def witnessRows : Fin 5 → List (Fin 12 × ℕ) :=
  ![[(0, 0x76543210), (1, 0x76543210)],
    [(2, 0x76543210), (3, 0x76543210), (4, 0x76543210), (3, 0x36147250)],
    [(5, 0x76543210), (6, 0x76543210), (6, 0x75643120), (6, 0x75461320),
      (6, 0x57641320), (6, 0x57463120), (6, 0x54763210), (6, 0x54327610)],
    [(7, 0x76543210), (8, 0x76543210), (8, 0x47653210), (9, 0x76543210)],
    [(10, 0x76543210), (11, 0x76543210), (11, 0x47653210), (11, 0x63417250)]]

private def witness (i : Fin 5) (code : ℕ) : Fin 12 × ℕ :=
  ((witnessRows i)[(characterCodes i).idxOf code]?).getD (0, 0)

private def WitnessValid (i : Fin 5) (code : ℕ) : Prop :=
  let w := witness i code
  let p := permutation w.2
  orderEightBinaryGroupId w.1 = i ∧
    (∀ a b, p a = p b → a = b) ∧
    (∀ a b, p (parentMul i a b) = parentMul i (p a) (p b)) ∧
    ∀ a, characterBit (representativeCode w.1) (p a) = characterBit code a

private instance (i : Fin 5) (code : ℕ) : Decidable (WitnessValid i code) := by
  unfold WitnessValid
  dsimp only
  infer_instance

private theorem witness_valid (i : Fin 5) :
    ∀ code ∈ characterCodes i, WitnessValid i code := by
  fin_cases i <;> decide +kernel

/-- Twelve marked models cover the binary characters on all order-eight groups. -/
theorem order_eight_binary_marked_cover (H : Type) [Group H] [Finite H]
    (hH : Nat.card H = 8) (χ : H →* Multiplicative (ZMod 2)) :
    ∃ j : Fin 12, ∃ e : H ≃* OrderEightParent (orderEightBinaryGroupId j),
      ∀ x, orderEightBinaryCharacter j (e x) = χ x := by
  obtain ⟨i, ⟨u⟩⟩ := order_eight_encoded_models H hH
  let f (a : Fin 8) : ZMod 2 := (χ (u.symm (a : OrderEightParent i))).toAdd
  obtain ⟨code, hmem, hcode⟩ := character_code_complete i f (by
    intro a b
    exact congrArg Multiplicative.toAdd
      ((χ.comp u.symm.toMonoidHom).map_mul (a : OrderEightParent i) (b : OrderEightParent i)))
  obtain ⟨htable, hinj, hmul, hchar⟩ := witness_valid i code hmem
  let w := witness i code
  let p := permutation w.2
  let e : OrderEightParent i ≃* OrderEightParent (orderEightBinaryGroupId w.1) :=
    { Equiv.ofBijective p ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩ with
      map_mul' a b := by
        change p (parentMul i a b) = parentMul (orderEightBinaryGroupId w.1) (p a) (p b)
        rw [show orderEightBinaryGroupId w.1 = i from htable]
        exact hmul a b }
  refine ⟨w.1, u.trans e, fun x => ?_⟩
  apply Multiplicative.toAdd.injective
  change characterBit (representativeCode w.1) (p (u x)) = (χ x).toAdd
  exact (hchar (u x)).trans ((hcode (u x)).symm.trans
    (congrArg (fun y : H => (χ y).toAdd) (u.symm_apply_apply x)))

/-- At most twelve order-twenty-four classes have a normal subgroup of order three. -/
theorem normal_three_twenty_four_binary_classes_le : gWith HasNormalThree 24 ≤ 12 := by
  have h := normal_three_two_power_classes_le_of_marked_cover (a := 3)
    (fun j => FiniteGrp.of (OrderEightParent (orderEightBinaryGroupId j)))
    orderEightBinaryCharacter order_eight_binary_marked_cover
  simpa only [Nat.card_fin, Nat.reducePow, Nat.reduceMul] using h

end Erdos1160

/-- info: 'Erdos1160.order_eight_binary_marked_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order_eight_binary_marked_cover

/-- info: 'Erdos1160.normal_three_twenty_four_binary_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_three_twenty_four_binary_classes_le
