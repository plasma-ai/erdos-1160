module

public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.TypeTags.Finite

/-!
# Actions of the cyclic group of order two

An action is determined by the image of the nonidentity element, which acts as
an involution. An equivalence of kernels that intertwines the two involutions
extends to the semidirect products.
-/

@[expose] public section

namespace Erdos1160

/-- The nonidentity element of the cyclic group of order two. -/
abbrev orderTwoGenerator : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1

theorem eq_one_or_orderTwoGenerator (x : Multiplicative (ZMod 2)) :
    x = 1 ∨ x = orderTwoGenerator := by
  revert x
  decide +kernel

theorem orderTwoGenerator_mul_self : orderTwoGenerator * orderTwoGenerator = 1 := by
  decide +kernel

/-- The generator acts as an involution on the kernel. -/
theorem orderTwoAction_involutive {A : Type*} [Group A]
    (φ : Multiplicative (ZMod 2) →* MulAut A) :
    Function.Involutive (φ orderTwoGenerator) := by
  intro x
  have h := congrArg (fun t => φ t x) orderTwoGenerator_mul_self
  simpa only [map_mul, MulAut.mul_apply, map_one, MulAut.one_apply] using h

/-- An involutive automorphism defines an action of the cyclic group of order two. -/
def orderTwoActionOfInvolutive {A : Type*} [Group A] (α : MulAut A)
    (hα : Function.Involutive α) : Multiplicative (ZMod 2) →* MulAut A where
  toFun t := if t = 1 then 1 else α
  map_one' := ite_eq_left rfl
  map_mul' x y := by
    have hgenerator : orderTwoGenerator ≠ 1 := by decide +kernel
    have hmul : α * α = 1 := by
      ext t
      exact hα t
    rcases eq_one_or_orderTwoGenerator x with rfl | rfl <;>
      rcases eq_one_or_orderTwoGenerator y with rfl | rfl <;>
      simp only [one_mul, mul_one, orderTwoGenerator_mul_self, hgenerator, ite_true, ite_false, hmul]

theorem orderTwoActionOfInvolutive_generator {A : Type*} [Group A] (α : MulAut A)
    (hα : Function.Involutive α) : orderTwoActionOfInvolutive α hα orderTwoGenerator = α := by
  change (if orderTwoGenerator = 1 then (1 : MulAut A) else α) = α
  exact ite_eq_right (show orderTwoGenerator ≠ 1 by decide +kernel)

/-- Intertwining the generator actions gives an isomorphism of semidirect products. -/
def orderTwoSemidirectCongr {A B : Type*} [Group A] [Group B]
    (φ : Multiplicative (ZMod 2) →* MulAut A) (ψ : Multiplicative (ZMod 2) →* MulAut B)
    (e : A ≃* B) (he : ∀ x, e (φ orderTwoGenerator x) = ψ orderTwoGenerator (e x)) :
    A ⋊[φ] Multiplicative (ZMod 2) ≃* B ⋊[ψ] Multiplicative (ZMod 2) := by
  refine SemidirectProduct.congr e (MulEquiv.refl _) ?_
  intro c
  rcases eq_one_or_orderTwoGenerator c with rfl | rfl
  · ext x
    simp
  · ext x
    exact he x

end Erdos1160
