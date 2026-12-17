module

public import Erdos1160.OrderTwelve
public import Mathlib.GroupTheory.SemidirectProduct

/-!
# Nontrivial Klein-four actions on a group of order three

Every nontrivial character of the binary plane is a coordinate projection
after a change of basis. The automorphism group of the cyclic group of order
three has order two, so the same change of basis normalizes its actions.
-/

@[expose] public section

namespace Erdos1160

private abbrev Klein := Multiplicative (ZMod 2 × ZMod 2)
private abbrev Two := Multiplicative (ZMod 2)
private abbrev Three := Multiplicative (ZMod 3)

private def basisX : Klein := Multiplicative.ofAdd (1, 0)

private def basisY : Klein := Multiplicative.ofAdd (0, 1)

private def twoGenerator : Two := Multiplicative.ofAdd 1

private def firstProjection : Klein →* Two where
  toFun z := Multiplicative.ofAdd (Multiplicative.toAdd z).1
  map_one' := rfl
  map_mul' _ _ := rfl

private def swapCoordinates : Klein ≃* Klein where
  toFun z := Multiplicative.ofAdd ((Multiplicative.toAdd z).2, (Multiplicative.toAdd z).1)
  invFun z := Multiplicative.ofAdd ((Multiplicative.toAdd z).2, (Multiplicative.toAdd z).1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

private def shear (z : Klein) : Klein :=
  Multiplicative.ofAdd ((Multiplicative.toAdd z).1 + (Multiplicative.toAdd z).2,
    (Multiplicative.toAdd z).2)

private theorem shear_twice : ∀ z : Klein, shear (shear z) = z := by
  decide +kernel

private theorem shear_mul : ∀ z w : Klein, shear (z * w) = shear z * shear w := by
  decide +kernel

private def shearCoordinates : Klein ≃* Klein where
  toFun := shear
  invFun := shear
  left_inv := shear_twice
  right_inv := shear_twice
  map_mul' := shear_mul

private theorem klein_character_eq (f g : Klein →* Two)
    (hx : f basisX = g basisX) (hy : f basisY = g basisY) : f = g := by
  have hcases : ∀ z : Klein, z = 1 ∨ z = basisX ∨ z = basisY ∨ z = basisX * basisY := by
    decide +kernel
  apply MonoidHom.ext
  intro z
  rcases hcases z with rfl | rfl | rfl | rfl
  · simp
  · exact hx
  · exact hy
  · rw [map_mul, map_mul, hx, hy]

private theorem exists_projection_change (f : Klein →* Two) (hf : f ≠ 1) :
    ∃ e : Klein ≃* Klein, firstProjection.comp e.toMonoidHom = f := by
  have hcases : ∀ z : Two, z = 1 ∨ z = twoGenerator := by decide +kernel
  rcases hcases (f basisX) with hx | hx <;> rcases hcases (f basisY) with hy | hy
  · exact (hf (klein_character_eq _ _ hx hy)).elim
  · exact ⟨swapCoordinates, klein_character_eq _ _ hx.symm hy.symm⟩
  · exact ⟨MulEquiv.refl _, klein_character_eq _ _ hx.symm hy.symm⟩
  · exact ⟨shearCoordinates, klein_character_eq _ _ hx.symm hy.symm⟩

/-- All nontrivial actions of the Klein-four group on the cyclic group of
order three give isomorphic semidirect products. -/
theorem exists_klein_action_on_three_model :
    ∃ ψ : Multiplicative (ZMod 2 × ZMod 2) →* MulAut (Multiplicative (ZMod 3)),
      ψ ≠ 1 ∧ ∀ φ, φ ≠ 1 →
        Nonempty (Multiplicative (ZMod 3) ⋊[φ] Multiplicative (ZMod 2 × ZMod 2) ≃*
          Multiplicative (ZMod 3) ⋊[ψ] Multiplicative (ZMod 2 × ZMod 2)) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hThree : Nat.card Three = 3 := by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hAut : Nat.card (MulAut Three) = 2 := by
    rw [IsCyclic.card_mulAut, hThree]
    decide
  have hTwo : Nat.card Two = 2 := by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  let e : MulAut Three ≃* Two := mulEquivOfPrimeCardEq hAut hTwo
  let ψ : Klein →* MulAut Three := e.symm.toMonoidHom.comp firstProjection
  refine ⟨ψ, ?_, ?_⟩
  · intro h
    have he := congrArg (fun a : MulAut Three => e a) (DFunLike.congr_fun h basisX)
    have hne : twoGenerator ≠ (1 : Two) := by decide +kernel
    change e (e.symm twoGenerator) = e (1 : MulAut Three) at he
    rw [e.apply_symm_apply, map_one] at he
    exact hne he
  · intro φ hφ
    let f := e.toMonoidHom.comp φ
    have hf : f ≠ 1 := by
      intro h
      apply hφ
      apply MonoidHom.ext
      intro z
      apply e.injective
      simpa [f] using DFunLike.congr_fun h z
    obtain ⟨v, hv⟩ := exists_projection_change f hf
    refine ⟨SemidirectProduct.congr (MulEquiv.refl Three) v ?_⟩
    intro z
    have hz : φ z = ψ (v z) := by
      apply e.injective
      simpa [f, ψ] using (DFunLike.congr_fun hv z).symm
    apply MulEquiv.ext
    intro t
    change φ z t = ψ (v z) t
    rw [hz]

/--
info: 'Erdos1160.exists_klein_action_on_three_model' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_klein_action_on_three_model

end Erdos1160
