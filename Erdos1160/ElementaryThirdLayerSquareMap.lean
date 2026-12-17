module

public import Erdos1160.ElementaryThirdLayerPairing

@[expose] public section

set_option autoImplicit false

open Subgroup

namespace Erdos1160

/-- Squaring on the second layer descends to a binary linear map into
coordinates for the central elementary third layer. -/
theorem exists_elementaryThirdLayer_square_map {G B : Type*} [Group G] [AddCommGroup B]
    [Module (ZMod 2) B]
    (hcent : exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)) ≤ center G) :
    let R := exponentTwoLayer (⊤ : Subgroup G)
    let K := exponentTwoLayer R
    let w (a : R) : ExponentTwoLayerSpace R := Additive.ofMul (QuotientGroup.mk' (K.subgroupOf R) a)
    ∀ e : K ≃* Multiplicative B, ∃ s : ExponentTwoLayerSpace R →ₗ[ZMod 2] B,
      ∀ a : R, ((e.symm (Multiplicative.ofAdd (s (w a)))) : G) = (a : G) ^ 2 := by
  intro R K w e
  have hsq := square_eq_one_of_binaryCoordinates e
  have hRK : ⁅R, ⊤⁆ ≤ K := le_sup_left
  let f : R →* Multiplicative B := e.toMonoidHom.comp
    ((centralSquare hcent hsq hRK le_rfl).codRestrict K (fun a => square_mem_exponentTwoLayer a.property))
  have hf : K.subgroupOf R ≤ f.ker := by
    intro a ha
    change e ⟨(a : G) ^ 2, _⟩ = 1
    rw [← map_one e]
    exact congrArg e (Subtype.ext (hsq a ha))
  let m : ExponentTwoLayerQuotient R →* Multiplicative B := QuotientGroup.lift (K.subgroupOf R) f hf
  let a : ExponentTwoLayerSpace R →+ B :=
    { toFun := fun x => (m x.toMul).toAdd
      map_zero' := by
        change (m 1).toAdd = 0
        rw [map_one]
        rfl
      map_add' := by
        intro x y
        change (m (x.toMul * y.toMul)).toAdd = (m x.toMul).toAdd + (m y.toMul).toAdd
        rw [map_mul]
        rfl }
  refine ⟨a.toZModLinearMap 2, fun x => ?_⟩
  change ((e.symm (e ⟨(x : G) ^ 2, _⟩)) : G) = _
  rw [e.symm_apply_apply]

end Erdos1160

/-- info: 'Erdos1160.exists_elementaryThirdLayer_square_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_elementaryThirdLayer_square_map
