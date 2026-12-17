module

public import Erdos1160.HigmanQuadraticTensor
public import Mathlib.LinearAlgebra.TensorProduct.Tower

@[expose] public section

set_option autoImplicit false

open scoped TensorProduct

namespace Erdos1160.Higman

open TensorProduct

abbrev ScalarExtendedBinarySpace (E : Type*) [Field E] [Algebra (ZMod 2) E] (d : ℕ) :=
  E ⊗[ZMod 2] (Fin d → ZMod 2)

/-- Extend the quadratic embedding to the tensor square over the new field. -/
noncomputable def quadraticTensorBaseChange (E : Type*) [Field E] [Algebra (ZMod 2) E] (d : ℕ) :
    E ⊗[ZMod 2] (Idx d → ZMod 2) →ₗ[E]
      (ScalarExtendedBinarySpace E d ⊗[E] ScalarExtendedBinarySpace E d) :=
  (AlgebraTensorModule.distribBaseChange (ZMod 2) E _ _).toLinearMap.comp
    ((quadraticTensorEmbedding d).baseChange E)

theorem quadraticTensorBaseChange_injective (E : Type*) [Field E] [Algebra (ZMod 2) E] (d : ℕ) :
    Function.Injective (quadraticTensorBaseChange E d) := by
  obtain ⟨g, hg⟩ := (quadraticTensorEmbedding d).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (quadraticTensorEmbedding_injective d))
  have h := congrArg (LinearMap.baseChange E) hg
  rw [LinearMap.baseChange_comp, LinearMap.baseChange_id] at h
  have hleft : Function.LeftInverse (g.baseChange E) ((quadraticTensorEmbedding d).baseChange E) :=
    fun u => LinearMap.congr_fun h u
  exact (AlgebraTensorModule.distribBaseChange (ZMod 2) E _ _).injective.comp hleft.injective

private theorem distribBaseChange_comp_swap {E : Type*} [Field E] [Algebra (ZMod 2) E] (d : ℕ) :
    let D := AlgebraTensorModule.distribBaseChange (ZMod 2) E (Fin d → ZMod 2) (Fin d → ZMod 2)
    (TensorProduct.comm E (ScalarExtendedBinarySpace E d) (ScalarExtendedBinarySpace E d)).toLinearMap.comp D.toLinearMap =
      D.toLinearMap.comp ((tensorSwap d).toLinearMap.baseChange E) := by
  dsimp only
  apply AlgebraTensorModule.ext
  intro a t
  induction t using TensorProduct.inductionOn with
  | tmul v w =>
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, AlgebraTensorModule.distribBaseChange_tmul,
        comm_tmul, LinearMap.baseChange_tmul, tensorSwap]
      rw [tmul_eq_smul_one_tmul a, tmul_eq_smul_one_tmul a, tmul_smul, smul_tmul']
  | add v w hv hw => rw [tmul_add, map_add, map_add, hv, hw]

theorem swap_quadraticTensorBaseChange (E : Type*) [Field E] [Algebra (ZMod 2) E] (d : ℕ)
    (u : E ⊗[ZMod 2] (Idx d → ZMod 2)) :
    TensorProduct.comm E (ScalarExtendedBinarySpace E d) (ScalarExtendedBinarySpace E d) (quadraticTensorBaseChange E d u) =
      quadraticTensorBaseChange E d u := by
  have h₀ : (tensorSwap d).toLinearMap.comp (quadraticTensorEmbedding d) = quadraticTensorEmbedding d := by
    apply LinearMap.ext
    intro x
    exact (mem_range_quadraticTensorEmbedding_iff _).mp ⟨x, rfl⟩
  have h := congrArg (LinearMap.baseChange E) h₀
  rw [LinearMap.baseChange_comp] at h
  have h' := congrArg (fun f => f.comp ((quadraticTensorEmbedding d).baseChange E))
    (distribBaseChange_comp_swap (E := E) d)
  simp only [LinearMap.comp_assoc, h] at h'
  exact LinearMap.congr_fun h' u

private theorem distribBaseChange_comp_map {E : Type*} [Field E] [Algebra (ZMod 2) E] {d : ℕ}
    (B : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2)) :
    let D := AlgebraTensorModule.distribBaseChange (ZMod 2) E (Fin d → ZMod 2) (Fin d → ZMod 2)
    D.toLinearMap.comp ((map B B).baseChange E) =
      (map (B.baseChange E) (B.baseChange E)).comp D.toLinearMap := by
  dsimp only
  apply AlgebraTensorModule.ext
  intro a t
  induction t using TensorProduct.inductionOn with
  | tmul v w =>
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, AlgebraTensorModule.distribBaseChange_tmul,
        map_tmul, LinearMap.baseChange_tmul]
  | add v w hv hw => rw [tmul_add, map_add, map_add, hv, hw]

/-- After scalar extension, the embedding still intertwines the two actions. -/
theorem quadraticTensorBaseChange_comp_equiv (E : Type*) [Field E] [Algebra (ZMod 2) E] {d : ℕ}
    (A : AddAut (Fin d → ZMod 2)) :
    let B := (A.toAddMonoidHom.toZModLinearMap 2).baseChange E
    (quadraticTensorBaseChange E d).comp ((quadraticCoordinateEquiv A).toLinearMap.baseChange E) =
      (map B B).comp (quadraticTensorBaseChange E d) := by
  let D := AlgebraTensorModule.distribBaseChange (ZMod 2) E (Fin d → ZMod 2) (Fin d → ZMod 2)
  let B := A.toAddMonoidHom.toZModLinearMap 2
  have h₀ : (quadraticTensorEmbedding d).comp (quadraticCoordinateEquiv A).toLinearMap =
      (map B B).comp (quadraticTensorEmbedding d) := quadraticTensorEmbedding_comp_equiv A
  change (D.toLinearMap.comp ((quadraticTensorEmbedding d).baseChange E)).comp
      ((quadraticCoordinateEquiv A).toLinearMap.baseChange E) =
    (map (B.baseChange E) (B.baseChange E)).comp (D.toLinearMap.comp ((quadraticTensorEmbedding d).baseChange E))
  rw [LinearMap.comp_assoc, ← LinearMap.baseChange_comp, h₀, LinearMap.baseChange_comp,
    ← LinearMap.comp_assoc, distribBaseChange_comp_map, LinearMap.comp_assoc]

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.quadraticTensorBaseChange_comp_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.quadraticTensorBaseChange_comp_equiv
