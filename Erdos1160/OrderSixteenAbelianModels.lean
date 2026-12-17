module

public import Erdos1160.OrderFortyEightNormalThree

/-!
# The abelian groups of order sixteen

Among the marked representatives with trivial character, five have
commutative multiplication. Explicit coordinate maps identify these
representatives with the five products of cyclic groups.
-/

@[expose] public section

namespace Erdos1160

local instance cyclicSixteenModelFintype : Fintype (Multiplicative (ZMod 16)) :=
  inferInstanceAs (Fintype (ZMod 16))
local instance cyclicSixteenModelDecidableEq : DecidableEq (Multiplicative (ZMod 16)) :=
  inferInstanceAs (DecidableEq (ZMod 16))

private def cyclicSixteenModelCoordinates (z : Multiplicative (ZMod 16)) : Fin 16 :=
  Fin.ofNat 16 (z.toAdd.val)

private theorem cyclicSixteenModelEquiv :
    Nonempty (Multiplicative (ZMod 16) ≃* OrderSixteenMarkedRep 2) := by
  have hi : Function.Injective cyclicSixteenModelCoordinates := by decide +kernel
  have hs : Function.Surjective cyclicSixteenModelCoordinates := by decide +kernel
  have hm : ∀ a b, cyclicSixteenModelCoordinates (a * b) =
      orderSixteenRepMul 2 (cyclicSixteenModelCoordinates a) (cyclicSixteenModelCoordinates b) := by
    decide +kernel
  exact ⟨{ Equiv.ofBijective cyclicSixteenModelCoordinates ⟨hi, hs⟩ with map_mul' := hm }⟩

local instance cyclicEightTwoModelFintype : Fintype (Multiplicative (ZMod 8 × ZMod 2)) :=
  inferInstanceAs (Fintype (ZMod 8 × ZMod 2))
local instance cyclicEightTwoModelDecidableEq : DecidableEq (Multiplicative (ZMod 8 × ZMod 2)) :=
  inferInstanceAs (DecidableEq (ZMod 8 × ZMod 2))

private def cyclicEightTwoModelCoordinates (z : Multiplicative (ZMod 8 × ZMod 2)) : Fin 16 :=
  Fin.ofNat 16 (z.toAdd.1.val + 8 * z.toAdd.2.val)

private theorem cyclicEightTwoModelEquiv :
    Nonempty (Multiplicative (ZMod 8 × ZMod 2) ≃* OrderSixteenMarkedRep 0) := by
  have hi : Function.Injective cyclicEightTwoModelCoordinates := by decide +kernel
  have hs : Function.Surjective cyclicEightTwoModelCoordinates := by decide +kernel
  have hm : ∀ a b, cyclicEightTwoModelCoordinates (a * b) =
      orderSixteenRepMul 0 (cyclicEightTwoModelCoordinates a) (cyclicEightTwoModelCoordinates b) := by
    decide +kernel
  exact ⟨{ Equiv.ofBijective cyclicEightTwoModelCoordinates ⟨hi, hs⟩ with map_mul' := hm }⟩

local instance cyclicFourFourModelFintype : Fintype (Multiplicative (ZMod 4 × ZMod 4)) :=
  inferInstanceAs (Fintype (ZMod 4 × ZMod 4))
local instance cyclicFourFourModelDecidableEq : DecidableEq (Multiplicative (ZMod 4 × ZMod 4)) :=
  inferInstanceAs (DecidableEq (ZMod 4 × ZMod 4))

private def cyclicFourFourModelCoordinates (z : Multiplicative (ZMod 4 × ZMod 4)) : Fin 16 :=
  Fin.ofNat 16 (z.toAdd.1.val + 4 * z.toAdd.2.val)

private theorem cyclicFourFourModelEquiv :
    Nonempty (Multiplicative (ZMod 4 × ZMod 4) ≃* OrderSixteenMarkedRep 17) := by
  have hi : Function.Injective cyclicFourFourModelCoordinates := by decide +kernel
  have hs : Function.Surjective cyclicFourFourModelCoordinates := by decide +kernel
  have hm : ∀ a b, cyclicFourFourModelCoordinates (a * b) =
      orderSixteenRepMul 17 (cyclicFourFourModelCoordinates a) (cyclicFourFourModelCoordinates b) := by
    decide +kernel
  exact ⟨{ Equiv.ofBijective cyclicFourFourModelCoordinates ⟨hi, hs⟩ with map_mul' := hm }⟩

local instance cyclicFourTwoTwoModelFintype : Fintype (Multiplicative (ZMod 4 × (Fin 2 → ZMod 2))) :=
  inferInstanceAs (Fintype (ZMod 4 × (Fin 2 → ZMod 2)))
local instance cyclicFourTwoTwoModelDecidableEq : DecidableEq (Multiplicative (ZMod 4 × (Fin 2 → ZMod 2))) :=
  inferInstanceAs (DecidableEq (ZMod 4 × (Fin 2 → ZMod 2)))

private def cyclicFourTwoTwoModelCoordinates (z : Multiplicative (ZMod 4 × (Fin 2 → ZMod 2))) : Fin 16 :=
  Fin.ofNat 16 (z.toAdd.1.val + 4 * (z.toAdd.2 0).val + 8 * (z.toAdd.2 1).val)

private theorem cyclicFourTwoTwoModelEquiv :
    Nonempty (Multiplicative (ZMod 4 × (Fin 2 → ZMod 2)) ≃* OrderSixteenMarkedRep 4) := by
  have hi : Function.Injective cyclicFourTwoTwoModelCoordinates := by decide +kernel
  have hs : Function.Surjective cyclicFourTwoTwoModelCoordinates := by decide +kernel
  have hm : ∀ a b, cyclicFourTwoTwoModelCoordinates (a * b) =
      orderSixteenRepMul 4 (cyclicFourTwoTwoModelCoordinates a) (cyclicFourTwoTwoModelCoordinates b) := by
    decide +kernel
  exact ⟨{ Equiv.ofBijective cyclicFourTwoTwoModelCoordinates ⟨hi, hs⟩ with map_mul' := hm }⟩

local instance elementarySixteenModelFintype : Fintype (Multiplicative (Fin 4 → ZMod 2)) :=
  inferInstanceAs (Fintype (Fin 4 → ZMod 2))
local instance elementarySixteenModelDecidableEq : DecidableEq (Multiplicative (Fin 4 → ZMod 2)) :=
  inferInstanceAs (DecidableEq (Fin 4 → ZMod 2))

private def elementarySixteenModelCoordinates (z : Multiplicative (Fin 4 → ZMod 2)) : Fin 16 :=
  Fin.ofNat 16 ((z.toAdd 0).val + 2 * (z.toAdd 1).val + 4 * (z.toAdd 2).val + 8 * (z.toAdd 3).val)

private theorem elementarySixteenModelEquiv :
    Nonempty (Multiplicative (Fin 4 → ZMod 2) ≃* OrderSixteenMarkedRep 19) := by
  have hi : Function.Injective elementarySixteenModelCoordinates := by decide +kernel
  have hs : Function.Surjective elementarySixteenModelCoordinates := by decide +kernel
  have hm : ∀ a b, elementarySixteenModelCoordinates (a * b) =
      orderSixteenRepMul 19 (elementarySixteenModelCoordinates a) (elementarySixteenModelCoordinates b) := by
    decide +kernel
  exact ⟨{ Equiv.ofBijective elementarySixteenModelCoordinates ⟨hi, hs⟩ with map_mul' := hm }⟩

private theorem commutative_trivial_mark_indices :
    ∀ j : Fin 42, (∀ x : Fin 16, orderSixteenRepCharacter j x = 0) →
      (∀ a b : Fin 16, orderSixteenRepMul j a b = orderSixteenRepMul j b a) →
      j = 2 ∨ j = 0 ∨ j = 17 ∨ j = 4 ∨ j = 19 := by
  decide +kernel

/-- Every abelian group of order sixteen is a product of cyclic groups of
one of these five types. -/
theorem order_sixteen_abelian_models (G : Type) [Group G] [Finite G] (hG : Nat.card G = 16)
    (hc : ∀ x y : G, x * y = y * x) :
    Nonempty (G ≃* Multiplicative (ZMod 16)) ∨
    Nonempty (G ≃* Multiplicative (ZMod 8 × ZMod 2)) ∨
    Nonempty (G ≃* Multiplicative (ZMod 4 × ZMod 4)) ∨
    Nonempty (G ≃* Multiplicative (ZMod 4 × (Fin 2 → ZMod 2))) ∨
    Nonempty (G ≃* Multiplicative (Fin 4 → ZMod 2)) := by
  obtain ⟨⟨j, hj⟩, ⟨u⟩⟩ := order_sixteen_models G hG
  have hcomm (a b : Fin 16) : orderSixteenRepMul j a b = orderSixteenRepMul j b a := by
    obtain ⟨x, hx⟩ := u.surjective (a : OrderSixteenMarkedRep j)
    obtain ⟨y, hy⟩ := u.surjective (b : OrderSixteenMarkedRep j)
    have hm (t s : G) : orderSixteenRepMul j (u t) (u s) = u (t * s) :=
      (u.map_mul t s).symm
    rw [← hx, ← hy, hm, hm, hc]
  rcases commutative_trivial_mark_indices j hj hcomm with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (cyclicSixteenModelEquiv.map fun e => u.trans e.symm)
  · exact Or.inr (Or.inl (cyclicEightTwoModelEquiv.map fun e => u.trans e.symm))
  · exact Or.inr (Or.inr (Or.inl (cyclicFourFourModelEquiv.map fun e => u.trans e.symm)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (cyclicFourTwoTwoModelEquiv.map fun e => u.trans e.symm))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (elementarySixteenModelEquiv.map fun e => u.trans e.symm))))

end Erdos1160

/-- info: 'Erdos1160.order_sixteen_abelian_models' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order_sixteen_abelian_models
