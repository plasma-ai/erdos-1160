module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.RingTheory.TensorProduct.Finite

@[expose] public section

set_option autoImplicit false

open scoped BigOperators TensorProduct

namespace Erdos1160.Higman

variable {K I : Type*} [Field K] [Fintype I]
  (M : I → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]

/-- Components of the tensor product of a finite product of blocks. -/
noncomputable def tensorPiBlocks [DecidableEq I] :
    ((∀ i, M i) ⊗[K] (∀ i, M i)) ≃ₗ[K] ∀ i j, M i ⊗[K] M j :=
  (TensorProduct.piLeft K (∀ i, M i) M).trans
    (LinearEquiv.piCongrRight fun i => TensorProduct.piRight K K (M i) M)

theorem tensorPiBlocks_tmul [DecidableEq I] (x y : ∀ i, M i) (i j : I) :
    tensorPiBlocks M (x ⊗ₜ[K] y) i j = x i ⊗ₜ[K] y j := by
  simp [tensorPiBlocks]

theorem tensorPiBlocks_swap [DecidableEq I] (z : (∀ i, M i) ⊗[K] (∀ i, M i)) (i j : I) :
    tensorPiBlocks M (TensorProduct.comm K (∀ i, M i) (∀ i, M i) z) i j =
      TensorProduct.comm K (M j) (M i) (tensorPiBlocks M z j i) := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp only [TensorProduct.comm_tmul, tensorPiBlocks_tmul]
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

theorem tensorPiBlocks_congr [DecidableEq I] (A : ∀ i, M i ≃ₗ[K] M i)
    (z : (∀ i, M i) ⊗[K] (∀ i, M i)) (i j : I) :
    tensorPiBlocks M (TensorProduct.congr (LinearEquiv.piCongrRight A) (LinearEquiv.piCongrRight A) z) i j =
      TensorProduct.congr (A i) (A j) (tensorPiBlocks M z i j) := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp only [TensorProduct.congr_tmul, tensorPiBlocks_tmul, LinearEquiv.piCongrRight_apply]
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

/-- The eigentensors fixed by factor swap. -/
def symmetricEigenspace {V : Type*} [AddCommGroup V] [Module K V] (A : V ≃ₗ[K] V) (μ : K) :
    Submodule K (V ⊗[K] V) :=
  Module.End.eigenspace (TensorProduct.congr A A).toLinearMap μ ⊓
    LinearMap.ker ((TensorProduct.comm K V V).toLinearMap - 1)

/-- A symmetric eigentensor from an ordered collection of invariant blocks
is determined by the components on and above the diagonal. -/
theorem finrank_symmetricEigenspace_le_block_sum [LinearOrder I] [∀ i, Module.Finite K (M i)]
    (A : ∀ i, M i ≃ₗ[K] M i) (μ : K) :
    Module.finrank K (symmetricEigenspace (LinearEquiv.piCongrRight A) μ) ≤
      ∑ i : I, ∑ j : {j : I // i ≤ j},
        Module.finrank K (Module.End.eigenspace (TensorProduct.congr (A i) (A j.val)).toLinearMap μ) := by
  classical
  let D := LinearEquiv.piCongrRight A
  let S := symmetricEigenspace D μ
  let T (i j : I) := Module.End.eigenspace (TensorProduct.congr (A i) (A j)).toLinearMap μ
  let P := tensorPiBlocks (K := K) M
  have heig (z : S) : TensorProduct.congr D D z.val = μ • z.val :=
    Module.End.mem_eigenspace_iff.mp z.property.1
  have hswap (z : S) : TensorProduct.comm K (∀ i, M i) (∀ i, M i) z.val = z.val := by
    have hz := LinearMap.mem_ker.mp z.property.2
    simpa only [LinearMap.sub_apply, LinearEquiv.coe_coe, Module.End.one_apply, sub_eq_zero] using hz
  have hmem (z : S) (i j : I) : P z.val i j ∈ T i j := by
    apply Module.End.mem_eigenspace_iff.mpr
    change TensorProduct.congr (A i) (A j) (P z.val i j) = μ • P z.val i j
    rw [← tensorPiBlocks_congr M A, heig, map_smul]
    rfl
  let keep : S →ₗ[K] (∀ i : I, ∀ j : {j : I // i ≤ j}, T i j.val) :=
    LinearMap.pi fun i => LinearMap.pi fun j =>
      ((LinearMap.proj j.val).comp ((LinearMap.proj i).comp (P.toLinearMap.comp S.subtype))).codRestrict
        (T i j.val) (fun z => hmem z i j.val)
  have hinj : Function.Injective keep := by
    intro x y hxy
    apply Subtype.ext
    apply P.injective
    funext i j
    have h (i j : I) (hij : i ≤ j) : P x.val i j = P y.val i j :=
      congrArg (fun p => (p i ⟨j, hij⟩).val) hxy
    by_cases hij : i ≤ j
    · exact h i j hij
    · have hji := h j i (le_of_not_ge hij)
      change P x.val i j = P y.val i j
      conv_lhs => rw [← hswap x, tensorPiBlocks_swap]
      conv_rhs => rw [← hswap y, tensorPiBlocks_swap]
      rw [hji]
  refine (LinearMap.finrank_le_finrank_of_injective hinj).trans_eq ?_
  rw [Module.finrank_pi_fintype K]
  simp_rw [Module.finrank_pi_fintype K]
  rfl

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.finrank_symmetricEigenspace_le_block_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.finrank_symmetricEigenspace_le_block_sum
