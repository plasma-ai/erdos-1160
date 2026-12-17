module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.FinCases

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

local notation "𝔽₂" => ZMod 2

/-- Any nonzero functional on a two-dimensional binary space can be the
first coordinate of a linear equivalence. -/
theorem exists_binaryTwoLinearEquiv_first_coordinate
    (ℓ : (Fin 2 → 𝔽₂) →ₗ[𝔽₂] 𝔽₂) (hℓ : ℓ ≠ 0) :
    ∃ e : (Fin 2 → 𝔽₂) ≃ₗ[𝔽₂] (Fin 2 → 𝔽₂), ∀ w, e w 0 = ℓ w := by
  let a : 𝔽₂ := ℓ (Pi.single 0 1)
  let b : 𝔽₂ := ℓ (Pi.single 1 1)
  have hformula (w : Fin 2 → 𝔽₂) : ℓ w = w 0 * a + w 1 * b := by
    have hw : w = w 0 • Pi.single 0 (1 : 𝔽₂) + w 1 • Pi.single 1 (1 : 𝔽₂) := by
      funext i
      fin_cases i <;> simp
    calc
      _ = ℓ (w 0 • Pi.single 0 1 + w 1 • Pi.single 1 1) := congrArg ℓ hw
      _ = _ := by simp only [map_add, map_smul, smul_eq_mul, a, b]
  have hz (x : 𝔽₂) : x = 0 ∨ x = 1 := by revert x; decide
  let P := LinearEquiv.finTwoArrow 𝔽₂ 𝔽₂
  rcases hz a with ha | ha <;> rcases hz b with hb | hb
  · exfalso
    apply hℓ
    apply LinearMap.ext
    intro w
    simp [hformula, ha, hb]
  · refine ⟨P.trans ((LinearEquiv.prodComm 𝔽₂ 𝔽₂ 𝔽₂).trans P.symm), fun w => ?_⟩
    change w 1 = ℓ w
    simp [hformula, ha, hb]
  · refine ⟨LinearEquiv.refl 𝔽₂ (Fin 2 → 𝔽₂), fun w => ?_⟩
    change w 0 = ℓ w
    simp [hformula, ha, hb]
  · let S : (𝔽₂ × 𝔽₂) ≃ₗ[𝔽₂] (𝔽₂ × 𝔽₂) :=
      { toFun := fun p => (p.1 + p.2, p.2)
        invFun := fun p => (p.1 - p.2, p.2)
        left_inv := fun p => Prod.ext (add_sub_cancel_right p.1 p.2) rfl
        right_inv := fun p => Prod.ext (sub_add_cancel p.1 p.2) rfl
        map_add' := fun p q => Prod.ext (add_add_add_comm p.1 q.1 p.2 q.2) rfl
        map_smul' := fun c p => Prod.ext (smul_add c p.1 p.2).symm rfl }
    refine ⟨P.trans (S.trans P.symm), fun w => ?_⟩
    change w 0 + w 1 = ℓ w
    simp [hformula, ha, hb]

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.exists_binaryTwoLinearEquiv_first_coordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.exists_binaryTwoLinearEquiv_first_coordinate
