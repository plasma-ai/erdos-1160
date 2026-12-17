module

public import Erdos1160.SimpleModuleCensus
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic

/-!
# Conjugacy representatives for irreducible linear actions
-/

@[expose] public section

set_option autoImplicit false

universe u

namespace Erdos1160

/-- A finite acting group has at most its order many conjugacy representatives
for irreducible actions on a fixed vector space. -/
theorem exists_irreducible_linear_action_census
    (k G V : Type u) [Field k] [Group G] [Finite G] [AddCommGroup V] [Module k V] :
    ∃ n : ℕ, n ≤ Nat.card G ∧ ∃ ψ : Fin n → G →* (V ≃ₗ[k] V),
      ∀ φ : G →* (V ≃ₗ[k] V),
        Representation.IsIrreducible
          ((LinearEquiv.automorphismGroup.toLinearMapMonoidHom (R := k) (M := V)).comp φ) →
          ∃ i, ∃ e : V ≃ₗ[k] V, ∀ g x, ψ i g x = e (φ g (e.symm x)) := by
  obtain ⟨n, hn, σ, _, hσ⟩ := exists_irreducible_representation_census k G V
  let toEnd := LinearEquiv.automorphismGroup.toLinearMapMonoidHom (R := k) (M := V)
  let toEquiv := LinearMap.GeneralLinearGroup.generalLinearEquiv k V
  let ψ (i : Fin n) : G →* (V ≃ₗ[k] V) := toEquiv.toMonoidHom.comp (σ i).asGroupHom
  have hψ (i : Fin n) : toEnd.comp (ψ i) = σ i := by
    ext g x
    change toEquiv ((σ i).asGroupHom g) x = σ i g x
    simp only [toEquiv, LinearMap.GeneralLinearGroup.coeFn_generalLinearEquiv,
      Representation.asGroupHom_apply]
  refine ⟨n, hn, ψ, ?_⟩
  intro φ hφ
  obtain ⟨i, ⟨e⟩⟩ := hσ (toEnd.comp φ) hφ
  refine ⟨i, e.toLinearEquiv, ?_⟩
  intro g x
  have h := Representation.IntertwiningMap.isIntertwining (toEnd.comp φ) (σ i)
    e.toIntertwiningMap g (e.toLinearEquiv.symm x)
  symm
  calc
    e.toLinearEquiv (φ g (e.toLinearEquiv.symm x)) =
        σ i g (e.toLinearEquiv (e.toLinearEquiv.symm x)) := h
    _ = σ i g x := by rw [e.toLinearEquiv.apply_symm_apply]
    _ = ψ i g x := (congrArg (fun ρ : Representation k G V => ρ g x) (hψ i)).symm

end Erdos1160
