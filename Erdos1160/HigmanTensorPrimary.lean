module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.RingTheory.Nilpotent.Basic

@[expose] public section

set_option autoImplicit false

open scoped TensorProduct

namespace Erdos1160.Higman

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- The tensor product of operators with scalar parts `a` and `b` and
nilpotent remainders again has a nilpotent remainder, with scalar part `a*b`. -/
theorem isNilpotent_tensor_map_sub_scalar (A : Module.End K V) (B : Module.End K W) (a b : K)
    (hA : IsNilpotent (A - a • 1)) (hB : IsNilpotent (B - b • 1)) :
    IsNilpotent (TensorProduct.map A B - (a * b) • 1) := by
  let N := A - a • 1
  let M := B - b • 1
  have hAs : A = N + a • 1 := (sub_add_cancel A (a • 1)).symm
  have hBs : B = M + b • 1 := (sub_add_cancel B (b • 1)).symm
  have hs : TensorProduct.map A B - (a * b) • 1 =
      TensorProduct.map N B + TensorProduct.map (a • 1 : Module.End K V) M := by
    conv_lhs => rw [hAs, TensorProduct.map_add_left]
    rw [add_sub_assoc]
    congr 1
    rw [hBs, TensorProduct.map_add_right]
    simp only [TensorProduct.map_smul_right, TensorProduct.map_smul_left, TensorProduct.map_one]
    rw [← mul_smul, mul_comm b a, add_sub_cancel_right]
  have hc : Commute (TensorProduct.map N B) (TensorProduct.map (a • 1 : Module.End K V) M) := by
    change _ * _ = _ * _
    rw [← TensorProduct.map_mul, ← TensorProduct.map_mul]
    congr 1
    · rw [mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
    · simp only [M, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  rw [hs]
  apply hc.isNilpotent_add
  · obtain ⟨n, hn⟩ := hA
    have hN : N ^ n = 0 := hn
    exact ⟨n, by simp only [TensorProduct.map_pow, hN, TensorProduct.map_zero_left]⟩
  · obtain ⟨n, hn⟩ := hB
    have hM : M ^ n = 0 := hn
    exact ⟨n, by simp only [TensorProduct.map_pow, hM, TensorProduct.map_zero_right]⟩

/-- A tensor product of two primary operators has zero eigenspace at
every scalar other than the product of their primary scalars. -/
theorem tensor_eigenspace_eq_bot_of_ne_mul (A : Module.End K V) (B : Module.End K W) (a b μ : K)
    (hA : IsNilpotent (A - a • 1)) (hB : IsNilpotent (B - b • 1)) (hμ : μ ≠ a * b) :
    Module.End.eigenspace (TensorProduct.map A B) μ = ⊥ := by
  let T := TensorProduct.map A B
  let P := T - (a * b) • 1
  obtain ⟨n, hn⟩ := isNilpotent_tensor_map_sub_scalar A B a b hA hB
  have hP : P ^ n = 0 := hn
  apply eq_bot_iff.mpr
  intro z hz
  have hv : T z = μ • z := Module.End.mem_eigenspace_iff.mp hz
  have hp : P z = (μ - a * b) • z := by
    simp only [P, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
      hv, sub_smul]
  have hpow (m : ℕ) : (P ^ m) z = (μ - a * b) ^ m • z := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul, hp, smul_smul, ← pow_succ]
  have hzero := hpow n
  rw [hP, LinearMap.zero_apply] at hzero
  exact (smul_eq_zero.mp hzero.symm).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr hμ))

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.tensor_eigenspace_eq_bot_of_ne_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.tensor_eigenspace_eq_bot_of_ne_mul
