module

public import Erdos1160.OrderTwentyFourNontrivialThreeChart
import all Erdos1160.OrderTwentyFourNormalTwoActions
import Erdos1160.EightAutomorphismOrder
import Erdos1160.TrivialThreeAction
import all Erdos1160.OrderOneTwentyNormalFiveNormalTwo

/-!
# Explicit order-three actions on the two admissible order-eight groups
-/

@[expose] public section

namespace Erdos1160

/-- The order-three permutation of each order-eight table. -/
def orderEightThreeStep (i : Fin 5) (x : Fin 8) : Fin 8 :=
  if i = 2 then (![0, 2, 4, 6, 1, 3, 5, 7] : Fin 8 → Fin 8) x
  else if i = 4 then (![0, 4, 2, 6, 7, 3, 5, 1] : Fin 8 → Fin 8) x
  else x

private theorem orderEightThreeStep_mul : ∀ (i : Fin 5) (x y : Fin 8),
    orderEightThreeStep i (parentMul i x y) =
      parentMul i (orderEightThreeStep i x) (orderEightThreeStep i y) := by
  decide +kernel

private theorem orderEightThreeStep_cube : ∀ (i : Fin 5) (x : Fin 8),
    orderEightThreeStep i (orderEightThreeStep i (orderEightThreeStep i x)) = x := by
  decide +kernel

private theorem orderEightThreeStep_at_one (i : OrderEightNontrivialThreeParent) :
    orderEightThreeStep i.val 1 ≠ 1 := by
  have h : ∀ j : Fin 5, j = 2 ∨ j = 4 → orderEightThreeStep j 1 ≠ 1 := by decide +kernel
  exact h i.val i.property

def orderEightThreeAut (i : Fin 5) : MulAut (OrderEightParent i) where
  toFun := orderEightThreeStep i
  invFun x := orderEightThreeStep i (orderEightThreeStep i x)
  left_inv := by exact orderEightThreeStep_cube i
  right_inv := by exact orderEightThreeStep_cube i
  map_mul' := by exact orderEightThreeStep_mul i

private theorem orderEightThreeAut_cube (i : Fin 5) : orderEightThreeAut i ^ 3 = 1 := by
  apply MulEquiv.ext
  intro x
  change orderEightThreeStep i (orderEightThreeStep i (orderEightThreeStep i x)) = x
  exact orderEightThreeStep_cube i x

/-- The cyclic group of order three acts by the explicit permutation. -/
def orderEightThreeAction (i : Fin 5) : Multiplicative (ZMod 3) →* MulAut (OrderEightParent i) where
  toFun z := orderEightThreeAut i ^ z.toAdd.val
  map_one' := by
    change orderEightThreeAut i ^ (0 : ZMod 3).val = 1
    rw [ZMod.val_zero, pow_zero]
  map_mul' z w := by
    change orderEightThreeAut i ^ (z.toAdd + w.toAdd).val =
      orderEightThreeAut i ^ z.toAdd.val * orderEightThreeAut i ^ w.toAdd.val
    rw [ZMod.val_add, ← pow_add]
    exact (pow_eq_pow_mod _ (orderEightThreeAut_cube i)).symm

@[simp] theorem orderEightThreeAction_generator (i : Fin 5) (x : OrderEightParent i) :
    orderEightThreeAction i (Multiplicative.ofAdd 1) x = orderEightThreeStep i x := by
  change (orderEightThreeAut i ^ (1 : ZMod 3).val) x = orderEightThreeStep i x
  rw [ZMod.val_one, pow_one]
  rfl

/-- The model complement of order 24 for a given order-eight subgroup. -/
abbrev OrderTwentyFourThreeModel (i : Fin 5) := OrderEightParent i ⋊[orderEightThreeAction i] (Multiplicative (ZMod 3))

instance (i : Fin 5) : Finite (OrderTwentyFourThreeModel i) :=
  Finite.of_equiv (OrderEightParent i × Three) SemidirectProduct.equivProd.symm

/-- Order 24 with normal Sylow two and nonnormal Sylow three has one of two
models, distinguished by its order-eight subgroup. -/
theorem order_twenty_four_nontrivial_three_models (H : Type) [Group H] [Finite H]
    (hH : Nat.card H = 24) (hP : ∃ P : Subgroup H, P.Normal ∧ Nat.card P = 8)
    (hno : ¬ ∃ Q : Subgroup H, Q.Normal ∧ Nat.card Q = 3) :
    ∃ i : OrderEightNontrivialThreeParent, Nonempty (H ≃* OrderTwentyFourThreeModel i.val) := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hThree : Nat.card Three = 3 := by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  obtain ⟨P, hPnormal, hPcard⟩ := hP
  let : P.Normal := hPnormal
  obtain ⟨i, ψ, ⟨e₁⟩⟩ := order_twenty_four_normal_eight_split H hH P hPcard
  have hψ := three_action_ne_one_of_not_hasNormalThree (G := FiniteGrp.of H) ψ e₁ hno
  let j : OrderEightNontrivialThreeParent := ⟨i, order_eight_parent_supports_nontrivial_three_action i ψ hψ⟩
  have hmodel : orderEightThreeAction i ≠ 1 := by
    intro h
    have hh := congrArg (fun φ : Three →* MulAut (OrderEightParent i) =>
      (φ threeGenerator (1 : Fin 8) : Fin 8)) h
    change orderEightThreeAction i (Multiplicative.ofAdd 1) (1 : Fin 8) = (1 : Fin 8) at hh
    have hstep := orderEightThreeAction_generator i (show OrderEightParent i from (1 : Fin 8))
    exact orderEightThreeStep_at_one j (hstep.symm.trans hh)
  have hAut := nine_not_dvd_card_mulAut_order_eight (P := OrderEightParent i) (Nat.card_fin 8)
  obtain ⟨e₂⟩ := semidirect_mulEquiv_of_prime_sq_not_dvd hThree hAut ψ
    (orderEightThreeAction i) hψ hmodel
  exact ⟨j, ⟨e₁.trans e₂⟩⟩

end Erdos1160
