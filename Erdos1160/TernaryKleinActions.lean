module

public import Erdos1160.TernaryDiagonalCertificate
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Klein four actions on the ternary plane

A pair of commuting involutions on the ternary plane admits a joint diagonal
basis. There are three choices for the first ordered diagonal and four choices
for the second, giving at most twelve semidirect products.
-/

namespace Erdos1160

local notation "Klein" => Multiplicative (ZMod 2 × ZMod 2)
local notation "V" => Multiplicative TernaryPlane

private abbrev KleinAction := Klein →* MulAut V

private def genX : Klein := Multiplicative.ofAdd (1, 0)
private def genY : Klein := Multiplicative.ofAdd (0, 1)

private theorem genX_sq : genX * genX = 1 := by decide +kernel
private theorem genY_sq : genY * genY = 1 := by decide +kernel
private theorem gen_comm : genX * genY = genY * genX := by decide +kernel

private theorem klein_cases :
    ∀ g : Klein, g = 1 ∨ g = genX ∨ g = genY ∨ g = genX * genY := by
  decide +kernel

private theorem kleinAction_ext {φ ψ : KleinAction}
    (hx : φ genX = ψ genX) (hy : φ genY = ψ genY) : φ = ψ := by
  apply MonoidHom.ext
  intro g
  rcases klein_cases g with rfl | rfl | rfl | rfl
  · simp
  · rw [hx]
  · rw [hy]
  · rw [map_mul, map_mul, hx, hy]

private def linearOfColumns (c : TernaryColumns) :
    TernaryPlane →ₗ[ZMod 3] TernaryPlane :=
  (LinearMap.fst (ZMod 3) (ZMod 3) (ZMod 3)).smulRight c.1 +
    (LinearMap.snd (ZMod 3) (ZMod 3) (ZMod 3)).smulRight c.2

private theorem linearOfColumns_apply (c : TernaryColumns) (x : TernaryPlane) :
    linearOfColumns c x = ternaryColumnsApply c x := rfl

private def columns (f : TernaryPlane →ₗ[ZMod 3] TernaryPlane) : TernaryColumns :=
  (f (1, 0), f (0, 1))

private theorem linearOfColumns_columns (f : TernaryPlane →ₗ[ZMod 3] TernaryPlane) :
    linearOfColumns (columns f) = f := by
  apply LinearMap.ext
  intro x
  have hx : x.1 • ((1, 0) : TernaryPlane) + x.2 • ((0, 1) : TernaryPlane) = x := by
    ext <;> simp
  rw [linearOfColumns_apply, ternaryColumnsApply]
  change x.1 • f (1, 0) + x.2 • f (0, 1) = f x
  rw [← map_smul, ← map_smul, ← map_add, hx]

private theorem columns_injective : Function.Injective columns :=
  Function.LeftInverse.injective linearOfColumns_columns

private theorem columns_linearOfColumns (c : TernaryColumns) :
    columns (linearOfColumns c) = c := by
  apply Prod.ext <;> simp [columns, linearOfColumns_apply, ternaryColumnsApply]

private theorem columns_comp (f g : TernaryPlane →ₗ[ZMod 3] TernaryPlane) :
    columns (f.comp g) = ternaryColumnsComp (columns f) (columns g) := by
  change (f (g (1, 0)), f (g (0, 1))) =
    (ternaryColumnsApply (columns f) (g (1, 0)), ternaryColumnsApply (columns f) (g (0, 1)))
  simp only [← linearOfColumns_apply, linearOfColumns_columns]

private def actionLinear (φ : KleinAction) (g : Klein) :
    TernaryPlane →ₗ[ZMod 3] TernaryPlane :=
  let f : TernaryPlane →+ TernaryPlane := (φ g).toAdditive.toAddMonoidHom
  f.toZModLinearMap 3

private theorem actionLinear_mul (φ : KleinAction) (g h : Klein) :
    actionLinear φ (g * h) = (actionLinear φ g).comp (actionLinear φ h) := by
  apply LinearMap.ext
  intro x
  change Multiplicative.toAdd (φ (g * h) (Multiplicative.ofAdd x)) =
    Multiplicative.toAdd (φ g (φ h (Multiplicative.ofAdd x)))
  rw [map_mul, MulAut.mul_apply]

private theorem actionLinear_one (φ : KleinAction) :
    actionLinear φ 1 = LinearMap.id := by
  apply LinearMap.ext
  intro x
  change Multiplicative.toAdd (φ 1 (Multiplicative.ofAdd x)) = x
  rw [map_one]
  rfl

private def actionColumns (φ : KleinAction) (g : Klein) : TernaryColumns :=
  columns (actionLinear φ g)

private theorem action_eq_of_columns_eq {φ ψ : KleinAction} {g : Klein}
    (h : actionColumns φ g = actionColumns ψ g) : φ g = ψ g := by
  have he := columns_injective h
  apply MulEquiv.ext
  intro x
  exact congrArg Multiplicative.ofAdd (DFunLike.congr_fun he (Multiplicative.toAdd x))

private def normalized (ij : Fin 3 × Fin 4) (φ : KleinAction) : Prop :=
  actionColumns φ genX = ternaryFirstDiag ij.1 ∧
  actionColumns φ genY = ternarySecondDiag ij.2

private theorem normalized_unique {ij : Fin 3 × Fin 4} {φ ψ : KleinAction}
    (hφ : normalized ij φ) (hψ : normalized ij ψ) : φ = ψ :=
  kleinAction_ext (action_eq_of_columns_eq (hφ.1.trans hψ.1.symm))
    (action_eq_of_columns_eq (hφ.2.trans hψ.2.symm))

private noncomputable def representative (ij : Fin 3 × Fin 4) : KleinAction := by
  classical
  exact if h : ∃ φ, normalized ij φ then h.choose else 1

private theorem normalized_representative (ij : Fin 3 × Fin 4)
    (h : ∃ φ, normalized ij φ) : normalized ij (representative ij) := by
  classical
  simpa only [representative, dite_eq_left h] using h.choose_spec

private theorem normalized_conjugate (φ : KleinAction) :
    ∃ ij : Fin 3 × Fin 4, ∃ ψ : KleinAction,
      normalized ij ψ ∧ Nonempty ((V ⋊[φ] Klein) ≃* (V ⋊[ψ] Klein)) := by
  have hId : columns (LinearMap.id : TernaryPlane →ₗ[ZMod 3] TernaryPlane) =
      ternaryColumnsId := rfl
  have hxx : ternaryColumnsComp (actionColumns φ genX) (actionColumns φ genX) =
      ternaryColumnsId := by
    rw [actionColumns, ← columns_comp, ← actionLinear_mul, genX_sq, actionLinear_one, hId]
  have hyy : ternaryColumnsComp (actionColumns φ genY) (actionColumns φ genY) =
      ternaryColumnsId := by
    rw [actionColumns, ← columns_comp, ← actionLinear_mul, genY_sq, actionLinear_one, hId]
  have hxy : ternaryColumnsComp (actionColumns φ genX) (actionColumns φ genY) =
      ternaryColumnsComp (actionColumns φ genY) (actionColumns φ genX) := by
    simp only [actionColumns, ← columns_comp, ← actionLinear_mul, gen_comm]
  obtain ⟨i, j, s, hs, hx, hy⟩ := exists_ternary_simultaneous_diagonal_columns
    (actionColumns φ genX) (actionColumns φ genY) hxx hyy hxy
  let f := linearOfColumns s
  have hf : Function.Injective f := by
    intro a b hab
    apply sub_eq_zero.mp
    apply hs
    change f (a - b) = 0
    rw [map_sub, hab, sub_self]
  let S := LinearEquiv.ofBijective f ⟨hf, Finite.injective_iff_surjective.mp hf⟩
  let e : V ≃* V := S.symm.toAddEquiv.toMultiplicative
  let ψ : KleinAction := (MulAut.congr e).toMonoidHom.comp
    (φ.comp (MulEquiv.refl Klein).symm.toMonoidHom)
  have conjugated_columns (g : Klein) (d : TernaryColumns)
      (h : ternaryColumnsComp (actionColumns φ g) s = ternaryColumnsComp s d) :
      actionColumns ψ g = d := by
    have hfg : (actionLinear φ g).comp f = f.comp (linearOfColumns d) := by
      apply columns_injective
      simpa only [columns_comp, columns_linearOfColumns, f, actionColumns] using h
    have hψ : actionLinear ψ g = linearOfColumns d := by
      apply LinearMap.ext
      intro x
      have he := DFunLike.congr_fun hfg x
      change actionLinear φ g (S x) = S (linearOfColumns d x) at he
      change S.symm (actionLinear φ g (S x)) = linearOfColumns d x
      rw [he, S.symm_apply_apply]
    simp only [actionColumns, hψ, columns_linearOfColumns]
  exact ⟨(i, j), ψ, ⟨conjugated_columns genX _ hx, conjugated_columns genY _ hy⟩,
    ⟨SemidirectProduct.congr' e (MulEquiv.refl Klein)⟩⟩

/-- Klein four actions on the ternary plane yield at most twelve semidirect
product isomorphism classes. -/
public theorem exists_representatives_ternary_plane_klein_actions :
    ∃ rep : Fin 12 → (Klein →* MulAut V),
      ∀ φ, ∃ i, Nonempty ((V ⋊[φ] Klein) ≃* (V ⋊[rep i] Klein)) := by
  let index : Fin 3 × Fin 4 ≃ Fin 12 := finProdFinEquiv
  refine ⟨representative ∘ index.symm, ?_⟩
  intro φ
  obtain ⟨ij, ψ, hψ, hiso⟩ := normalized_conjugate φ
  have hrep := normalized_representative ij ⟨ψ, hψ⟩
  rw [normalized_unique hψ hrep] at hiso
  refine ⟨index ij, ?_⟩
  change Nonempty ((V ⋊[φ] Klein) ≃* (V ⋊[representative (index.symm (index ij))] Klein))
  rw [index.symm_apply_apply]
  exact hiso

end Erdos1160

/-- info: 'Erdos1160.exists_representatives_ternary_plane_klein_actions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_representatives_ternary_plane_klein_actions
