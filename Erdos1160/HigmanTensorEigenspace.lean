module

public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.RingTheory.TensorProduct.Finite

@[expose] public section

set_option autoImplicit false

open scoped TensorProduct

namespace Erdos1160.Higman

variable {K V W : Type*} [Field K]
  [AddCommGroup V] [Module K V] [Module.Finite K V]
  [AddCommGroup W] [Module K W] [Module.Finite K W]

/-- If the first dual factor is cyclic, evaluating at a cyclic generator
determines any eigentensor. Its eigenspace has at most the dimension of the
second factor. -/
theorem finrank_tensor_eigenspace_le_of_leftDualCyclic
    (A : V ≃ₗ[K] V) (B : W ≃ₗ[K] W) (μ : K) (v : Module.Dual K V)
    (hv : Submodule.span K (Set.range (fun n : ℕ => (A.dualMap ^ n) v)) = ⊤) :
    Module.finrank K (Module.End.eigenspace (TensorProduct.congr A B).toLinearMap μ) ≤
      Module.finrank K W := by
  let T := TensorProduct.congr A B
  let S := Module.End.eigenspace T.toLinearMap μ
  let E : V ⊗[K] W ≃ₗ[K] Module.Dual K V →ₗ[K] W :=
    (TensorProduct.congr (Module.evalEquiv K V) (LinearEquiv.refl K W)).trans
      (dualTensorHomEquiv K (Module.Dual K V) W)
  have hT (z : V ⊗[K] W) (x : Module.Dual K V) : E (T z) x = B (E z (A.dualMap x)) := by
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      simp [E, T, Module.evalEquiv_apply, Module.Dual.eval_apply]
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  have hP (z : S) (x : Module.Dual K V) :
      B (E z.val (A.dualMap x)) = μ • E z.val x := by
    have hz : T z.val = μ • z.val := Module.End.mem_eigenspace_iff.mp z.property
    rw [← hT, hz, map_smul, LinearMap.smul_apply]
  let eval : S →ₗ[K] W := ((LinearMap.applyₗ (R := K) v).comp E.toLinearMap).comp S.subtype
  have heval : Function.Injective eval := by
    intro a b h
    apply Subtype.ext
    apply E.injective
    apply LinearMap.ext_on_range hv
    intro n
    induction n with
    | zero =>
      change E a.val v = E b.val v at h
      simpa using h
    | succ n ih =>
      apply B.injective
      simp only [pow_succ', LinearEquiv.mul_apply, hP, ih]
  exact LinearMap.finrank_le_finrank_of_injective heval

/-- With cyclic dual factors the dimension of any eigenspace of the tensor
product is bounded by the smaller of the two factor dimensions. -/
theorem finrank_tensor_eigenspace_le_min_of_dualsCyclic
    (A : V ≃ₗ[K] V) (B : W ≃ₗ[K] W) (μ : K) (v : Module.Dual K V) (w : Module.Dual K W)
    (hv : Submodule.span K (Set.range (fun n : ℕ => (A.dualMap ^ n) v)) = ⊤)
    (hw : Submodule.span K (Set.range (fun n : ℕ => (B.dualMap ^ n) w)) = ⊤) :
    Module.finrank K (Module.End.eigenspace (TensorProduct.congr A B).toLinearMap μ) ≤
      min (Module.finrank K V) (Module.finrank K W) := by
  refine le_min ?_ (finrank_tensor_eigenspace_le_of_leftDualCyclic A B μ v hv)
  let T := TensorProduct.congr A B
  let T' := TensorProduct.congr B A
  let S := Module.End.eigenspace T.toLinearMap μ
  let S' := Module.End.eigenspace T'.toLinearMap μ
  let swap := TensorProduct.comm K V W
  have hcomm (z : V ⊗[K] W) : T' (swap z) = swap (T z) := by
    induction z using TensorProduct.inductionOn with
    | tmul a b => simp [T, T', swap]
    | add a b ha hb => simp only [map_add, ha, hb]
  let lift : S →ₗ[K] S' := (swap.toLinearMap.comp S.subtype).codRestrict S' (fun z => by
    have hz : T z.val = μ • z.val := Module.End.mem_eigenspace_iff.mp z.property
    apply Module.End.mem_eigenspace_iff.mpr
    change T' (swap z.val) = μ • swap z.val
    rw [hcomm, hz, map_smul])
  have hlift : Function.Injective lift := by
    intro a b h
    apply Subtype.ext
    exact swap.injective (congrArg Subtype.val h)
  exact (LinearMap.finrank_le_finrank_of_injective hlift).trans
    (finrank_tensor_eigenspace_le_of_leftDualCyclic B A μ w hw)

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.finrank_tensor_eigenspace_le_min_of_dualsCyclic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.finrank_tensor_eigenspace_le_min_of_dualsCyclic
