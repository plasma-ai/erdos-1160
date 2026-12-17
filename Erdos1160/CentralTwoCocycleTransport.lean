module

public import Erdos1160.CentralTwoCoordinates
import Mathlib.Tactic.Abel

/-!
# Isomorphisms of binary central extension models

A quotient isomorphism and a change of the chosen lifts give an
isomorphism of the extensions. The test on the factor sets is additive.
-/

@[expose] public section

namespace Erdos1160

variable {Q R : Type*} [Group Q] [Group R]

/-- Compatibility of two factor sets under a quotient isomorphism and a
change (u) of the section. -/
def CentralTwoTransport (a : Q ≃* R) (f : Q → Q → ZMod 2)
    (g : R → R → ZMod 2) (u : Q → ZMod 2) : Prop :=
  ∀ x y, f x y + u (x * y) = u x + u y + g (a x) (a y)

theorem CentralTwoTransport.zero (a : Q ≃* R) : CentralTwoTransport a 0 0 0 := by
  intro x y
  simp

theorem CentralTwoTransport.add {a : Q ≃* R}
    {f₁ f₂ : Q → Q → ZMod 2} {g₁ g₂ : R → R → ZMod 2} {u₁ u₂ : Q → ZMod 2}
    (h₁ : CentralTwoTransport a f₁ g₁ u₁) (h₂ : CentralTwoTransport a f₂ g₂ u₂) :
    CentralTwoTransport a (f₁ + f₂) (g₁ + g₂) (u₁ + u₂) := by
  intro x y
  change f₁ x y + f₂ x y + (u₁ (x * y) + u₂ (x * y)) =
    u₁ x + u₂ x + (u₁ y + u₂ y) + (g₁ (a x) (a y) + g₂ (a x) (a y))
  calc
    _ = (f₁ x y + u₁ (x * y)) + (f₂ x y + u₂ (x * y)) := by abel
    _ = (u₁ x + u₁ y + g₁ (a x) (a y)) + (u₂ x + u₂ y + g₂ (a x) (a y)) := by
      rw [h₁ x y, h₂ x y]
    _ = _ := by abel

/-- A compatible change of lift induces a multiplicative equivalence which
acts by the given isomorphism on the quotient coordinate. -/
def centralTwo_mulEquiv_of_transport (a : Q ≃* R)
    {f : Q → Q → ZMod 2} {g : R → R → ZMod 2} {u : Q → ZMod 2}
    (hf : IsCentralTwoCocycle f) (hg : IsCentralTwoCocycle g)
    (h : CentralTwoTransport a f g u) :
    @MulEquiv (Q × ZMod 2) (R × ZMod 2) (centralTwoGroup f hf).toMul (centralTwoGroup g hg).toMul :=
  @MulEquiv.mk _ _ (centralTwoGroup f hf).toMul (centralTwoGroup g hg).toMul
    { toFun := fun x => (a x.1, x.2 + u x.1)
      invFun := fun y => (a.symm y.1, y.2 - u (a.symm y.1))
      left_inv := fun x => Prod.ext (a.symm_apply_apply x.1)
        (by simp only [a.symm_apply_apply, add_sub_cancel_right])
      right_inv := fun y => Prod.ext (a.apply_symm_apply y.1) (by simp only [sub_add_cancel]) }
    (fun x y => by
      apply Prod.ext
      · exact map_mul a x.1 y.1
      · change x.2 + y.2 + f x.1 y.1 + u (x.1 * y.1) =
          x.2 + u x.1 + (y.2 + u y.1) + g (a x.1) (a y.1)
        calc
          _ = x.2 + y.2 + (f x.1 y.1 + u (x.1 * y.1)) := by abel
          _ = x.2 + y.2 + (u x.1 + u y.1 + g (a x.1) (a y.1)) := by rw [h x.1 y.1]
          _ = _ := by abel)

/-- The transport map sends the first coordinate through the quotient isomorphism. -/
theorem centralTwo_mulEquiv_of_transport_fst (a : Q ≃* R)
    {f : Q → Q → ZMod 2} {g : R → R → ZMod 2} {u : Q → ZMod 2}
    (hf : IsCentralTwoCocycle f) (hg : IsCentralTwoCocycle g)
    (h : CentralTwoTransport a f g u) (x : Q × ZMod 2) :
    (centralTwo_mulEquiv_of_transport a hf hg h x).1 = a x.1 := rfl

end Erdos1160
