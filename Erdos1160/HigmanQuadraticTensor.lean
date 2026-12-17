module

public import Erdos1160.HigmanInvariantKernelCount
public import Mathlib.LinearAlgebra.TensorProduct.Basis

@[expose] public section

set_option autoImplicit false

open scoped TensorProduct

namespace Erdos1160.Higman

/-- The index of a product of two coordinates. -/
def orderedCoordinatePair {d : ℕ} (p : Fin d × Fin d) : Idx d :=
  if h : p.1 ≤ p.2 then ⟨p, h⟩ else ⟨p.swap, (lt_of_not_ge h).le⟩

theorem orderedCoordinatePair_swap {d : ℕ} (p : Fin d × Fin d) :
    orderedCoordinatePair p.swap = orderedCoordinatePair p := by
  rcases p with ⟨i, j⟩
  rcases lt_trichotomy i j with h | rfl | h
  · simp [orderedCoordinatePair, h.le, not_le_of_gt h]
  · rfl
  · simp [orderedCoordinatePair, h.le, not_le_of_gt h]

/-- The standard ordered coordinates of a tensor of binary vectors. -/
noncomputable def quadraticTensorCoordinates (d : ℕ) :
    ((Fin d → ZMod 2) ⊗[ZMod 2] (Fin d → ZMod 2)) ≃ₗ[ZMod 2] (Fin d × Fin d → ZMod 2) :=
  ((Pi.basisFun (ZMod 2) (Fin d)).tensorProduct (Pi.basisFun (ZMod 2) (Fin d))).equivFun

theorem quadraticTensorCoordinates_tmul {d : ℕ} (v w : Fin d → ZMod 2) (p : Fin d × Fin d) :
    quadraticTensorCoordinates d (v ⊗ₜ[ZMod 2] w) p = v p.1 * w p.2 := by
  rcases p with ⟨i, j⟩
  simp [quadraticTensorCoordinates, Module.Basis.equivFun_apply, mul_comm]

/-- Copy each unordered coordinate to its ordered positions. -/
def orderedCoordinateMap (d : ℕ) : (Idx d → ZMod 2) →ₗ[ZMod 2] (Fin d × Fin d → ZMod 2) :=
  { toFun := fun x p => x (orderedCoordinatePair p)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

/-- The quadratic coordinates embed as tensors invariant under swapping the factors. -/
noncomputable def quadraticTensorEmbedding (d : ℕ) :
    (Idx d → ZMod 2) →ₗ[ZMod 2] ((Fin d → ZMod 2) ⊗[ZMod 2] (Fin d → ZMod 2)) :=
  (quadraticTensorCoordinates d).symm.toLinearMap.comp (orderedCoordinateMap d)

theorem quadraticTensorCoordinates_embedding {d : ℕ} (x : Idx d → ZMod 2) (p : Fin d × Fin d) :
    quadraticTensorCoordinates d (quadraticTensorEmbedding d x) p = x (orderedCoordinatePair p) := by
  change quadraticTensorCoordinates d ((quadraticTensorCoordinates d).symm (orderedCoordinateMap d x)) p = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

theorem quadraticTensorEmbedding_injective (d : ℕ) : Function.Injective (quadraticTensorEmbedding d) := by
  intro x y h
  funext p
  have hp := congrArg (fun t => quadraticTensorCoordinates d t p.val) h
  rw [quadraticTensorCoordinates_embedding, quadraticTensorCoordinates_embedding] at hp
  simpa [orderedCoordinatePair, p.property] using hp

theorem quadraticTensorEmbedding_apply {d : ℕ} (v : Fin d → ZMod 2) :
    quadraticTensorEmbedding d (quadraticCoordinates v) = v ⊗ₜ[ZMod 2] v := by
  apply (quadraticTensorCoordinates d).injective
  funext p
  rw [quadraticTensorCoordinates_embedding, quadraticTensorCoordinates_tmul]
  rcases p with ⟨i, j⟩
  by_cases h : i ≤ j <;> simp [orderedCoordinatePair, quadraticCoordinates, h, mul_comm]

noncomputable def tensorSwap (d : ℕ) :=
  TensorProduct.comm (ZMod 2) (Fin d → ZMod 2) (Fin d → ZMod 2)

theorem quadraticTensorCoordinates_swap {d : ℕ}
    (t : (Fin d → ZMod 2) ⊗[ZMod 2] (Fin d → ZMod 2)) (p : Fin d × Fin d) :
    quadraticTensorCoordinates d (tensorSwap d t) p = quadraticTensorCoordinates d t p.swap := by
  induction t using TensorProduct.inductionOn with
  | tmul v w => simp [tensorSwap, quadraticTensorCoordinates_tmul, mul_comm]
  | add s t hs ht => simp only [map_add, Pi.add_apply, hs, ht]

/-- The image of the quadratic coordinate embedding is the full symmetric tensor space. -/
theorem mem_range_quadraticTensorEmbedding_iff {d : ℕ}
    (t : (Fin d → ZMod 2) ⊗[ZMod 2] (Fin d → ZMod 2)) :
    t ∈ (quadraticTensorEmbedding d).range ↔ tensorSwap d t = t := by
  constructor
  · rintro ⟨x, rfl⟩
    apply (quadraticTensorCoordinates d).injective
    funext p
    simp only [quadraticTensorCoordinates_swap, quadraticTensorCoordinates_embedding, orderedCoordinatePair_swap]
  · intro ht
    refine ⟨fun p => quadraticTensorCoordinates d t p.val, ?_⟩
    apply (quadraticTensorCoordinates d).injective
    funext p
    rw [quadraticTensorCoordinates_embedding]
    rcases p with ⟨i, j⟩
    by_cases h : i ≤ j
    · simp [orderedCoordinatePair, h]
    · simpa [orderedCoordinatePair, h, quadraticTensorCoordinates_swap] using
        congrArg (fun x => quadraticTensorCoordinates d x (i, j)) ht

/-- The tensor embedding intertwines a binary change of basis and its quadratic action. -/
theorem quadraticTensorEmbedding_comp_equiv {d : ℕ} (A : AddAut (Fin d → ZMod 2)) :
    let E : (Fin d → ZMod 2) ≃ₗ[ZMod 2] (Fin d → ZMod 2) :=
      { A with map_smul' := (A.toAddMonoidHom.toZModLinearMap 2).map_smul }
    (quadraticTensorEmbedding d).comp (quadraticCoordinateEquiv A).toLinearMap =
      (TensorProduct.congr E E).toLinearMap.comp (quadraticTensorEmbedding d) := by
  dsimp only
  apply LinearMap.ext_on_range (span_range_quadraticCoordinates d)
  intro v
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, quadraticCoordinateEquiv_apply,
    quadraticTensorEmbedding_apply, TensorProduct.congr_tmul]
  rfl

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.quadraticTensorEmbedding_comp_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.quadraticTensorEmbedding_comp_equiv
