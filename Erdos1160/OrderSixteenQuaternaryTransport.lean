module

public import Erdos1160.OrderThirtyTwoMarkedCoordinates
public import Erdos1160.OrderSixteenCocycleAutomorphisms
import all Erdos1160.OrderThirtyTwoMarkedCoordinates

/-!
# Transport of quaternary characters on groups of order sixteen

A word in the verified automorphism rows gives an automorphism of an
order-sixteen table. An action chart can therefore record short words in
those rows to cover each character by one of the chart representatives.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

/-- The label permutation obtained by composing the listed automorphism rows. -/
def orderSixteenQuaternaryWordPerm (i : Fin 14) : List ℕ → Fin 16 → Fin 16
  | [], a => a
  | g :: w, a =>
      if g < order16AutCount i then order16AutPerm i g (orderSixteenQuaternaryWordPerm i w a)
      else orderSixteenQuaternaryWordPerm i w a

private def orderSixteenAutEquiv (i : Fin 14) (g : Fin (order16AutCount i)) :
    OrderThirtyTwoQuotient i ≃* OrderThirtyTwoQuotient i :=
  { order16AutEquiv i g with map_mul' := order16Aut_mul i g }

private def orderSixteenWordEquiv (i : Fin 14) : List ℕ →
    OrderThirtyTwoQuotient i ≃* OrderThirtyTwoQuotient i
  | [] => MulEquiv.refl _
  | g :: w =>
      if h : g < order16AutCount i then
        (orderSixteenWordEquiv i w).trans (orderSixteenAutEquiv i ⟨g, h⟩)
      else orderSixteenWordEquiv i w

private theorem orderSixteenWordEquiv_apply (i : Fin 14) (w : List ℕ)
    (a : OrderThirtyTwoQuotient i) :
    (orderSixteenWordEquiv i w a : Fin 16) = orderSixteenQuaternaryWordPerm i w a := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    change (_ : Fin 16) = (if g < order16AutCount i then
      order16AutPerm i g (orderSixteenQuaternaryWordPerm i w a)
      else orderSixteenQuaternaryWordPerm i w a)
    by_cases h : g < order16AutCount i
    · rw [orderSixteenWordEquiv, dite_eq_left h, ite_eq_left h]
      exact congrArg (order16AutPerm i g) ih
    · rw [orderSixteenWordEquiv, dite_eq_right h, ite_eq_right h]
      exact ih

/-- The marked table index underlying a quaternary chart entry. -/
def orderSixteenQuaternaryGroupIdOfCodes {m : ℕ} (base : Fin m → Fin 14) (j : Fin m) : Fin 42 :=
  orderSixteenCocycleParentId (base j)

/-- A quaternary chart entry defines a character of the associated group. -/
def orderSixteenQuaternaryCharacterOfCodes {m : ℕ} (base : Fin m → Fin 14) (value : Fin m → Fin 16 → ZMod 4)
    (hOne : ∀ j, value j 0 = 0)
    (hMul : ∀ j a b, value j (orderSixteenCocycleParentMul (base j) a b) = value j a + value j b)
    (j : Fin m) : OrderSixteenMarkedRep (orderSixteenQuaternaryGroupIdOfCodes base j) →*
      Multiplicative (ZMod 4) where
  toFun a := Multiplicative.ofAdd (value j a)
  map_one' := congrArg Multiplicative.ofAdd (hOne j)
  map_mul' a b := congrArg Multiplicative.ofAdd (hMul j a b)

/-- A coverage check on the order-sixteen tables transports to every group
of order sixteen and every character attaining an odd value. -/
theorem order_sixteen_onto_quaternary_marked_cover_of_codes {m : ℕ}
    (base : Fin m → Fin 14) (value : Fin m → Fin 16 → ZMod 4)
    (hOne : ∀ j, value j 0 = 0)
    (hMul : ∀ j a b, value j (orderSixteenCocycleParentMul (base j) a b) = value j a + value j b)
    (hCover : ∀ (i : Fin 14) (f : Fin 16 → ZMod 4), f 0 = 0 →
      (∀ a b, f (orderSixteenCocycleParentMul i a b) = f a + f b) →
      (∃ a, f a = 1 ∨ f a = 3) →
      ∃ (j : Fin m) (w : List ℕ), base j = i ∧
        ∀ a, value j (orderSixteenQuaternaryWordPerm i w a) = f a)
    (P : Type) [Group P] [Finite P] (hP : Nat.card P = 16)
    (χ : P →* Multiplicative (ZMod 4)) (hχ : ∃ x, (χ x).toAdd = 1 ∨ (χ x).toAdd = 3) :
    ∃ j : Fin m, ∃ e : P ≃* OrderSixteenMarkedRep (orderSixteenQuaternaryGroupIdOfCodes base j),
      ∀ x, orderSixteenQuaternaryCharacterOfCodes base value hOne hMul j (e x) = χ x := by
  obtain ⟨i, ⟨e⟩⟩ := order_thirty_two_parent_of_quotient P hP
  let χ' := χ.comp e.symm.toMonoidHom
  let f (a : Fin 16) := (χ' (a : OrderThirtyTwoQuotient i)).toAdd
  have hfOne : f 0 = 0 := congrArg Multiplicative.toAdd χ'.map_one
  have hfMul (a b : Fin 16) : f (orderSixteenCocycleParentMul i a b) = f a + f b :=
    congrArg Multiplicative.toAdd (χ'.map_mul (a : OrderThirtyTwoQuotient i) b)
  have hfOdd : ∃ a, f a = 1 ∨ f a = 3 := by
    obtain ⟨x, hx⟩ := hχ
    refine ⟨e x, ?_⟩
    change (χ (e.symm (e x))).toAdd = 1 ∨ (χ (e.symm (e x))).toAdd = 3
    rwa [e.symm_apply_apply]
  obtain ⟨j, w, hji, hj⟩ := hCover i f hfOne hfMul hfOdd
  subst i
  refine ⟨j, e.trans (orderSixteenWordEquiv (base j) w), ?_⟩
  intro x
  change Multiplicative.ofAdd (value j (orderSixteenWordEquiv (base j) w (e x))) = χ x
  calc
    _ = Multiplicative.ofAdd (value j (orderSixteenQuaternaryWordPerm (base j) w (e x))) :=
      congrArg (Multiplicative.ofAdd ∘ value j) (orderSixteenWordEquiv_apply (base j) w (e x))
    _ = Multiplicative.ofAdd (f (e x)) := congrArg Multiplicative.ofAdd (hj (e x))
    _ = χ x := by
      change Multiplicative.ofAdd (χ (e.symm (e x))).toAdd = χ x
      rw [e.symm_apply_apply, ofAdd_toAdd]

end Erdos1160

/-- info: 'Erdos1160.order_sixteen_onto_quaternary_marked_cover_of_codes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order_sixteen_onto_quaternary_marked_cover_of_codes
