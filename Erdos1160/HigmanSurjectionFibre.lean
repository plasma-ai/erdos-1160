module

public import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

variable {K V W : Type*} [Field K] [AddCommGroup V] [AddCommGroup W]
  [Module K V] [Module K W]

/-- Surjections with a specified kernel are exactly the coordinate choices
on its quotient. -/
noncomputable def surjectionsWithKernelEquiv (N : Submodule K V) :
    {f : V →ₗ[K] W // Function.Surjective f ∧ f.ker = N} ≃ ((V ⧸ N) ≃ₗ[K] W) where
  toFun f := (Submodule.quotEquivOfEq N f.val.ker f.property.2.symm).trans
    (f.val.quotKerEquivOfSurjective f.property.1)
  invFun e := ⟨e.toLinearMap.comp N.mkQ, e.surjective.comp N.mkQ_surjective, by
    ext x
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe,
      e.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]⟩
  left_inv f := by
    apply Subtype.ext
    ext x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
      Submodule.mkQ_apply, Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]
  right_inv e := by
    apply LinearEquiv.ext
    intro q
    obtain ⟨x,rfl⟩ := N.mkQ_surjective q
    simp only [Submodule.mkQ_apply, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
      LinearMap.quotKerEquivOfSurjective_apply_mk, LinearMap.comp_apply, LinearEquiv.coe_coe]

/-- Each nonempty fixed-kernel fibre has the cardinality of the target linear group. -/
theorem card_surjectionsWithKernel (N : Submodule K V) (e : (V ⧸ N) ≃ₗ[K] W) :
    Nat.card {f : V →ₗ[K] W // Function.Surjective f ∧ f.ker = N} = Nat.card (W ≃ₗ[K] W) := by
  rw [Nat.card_congr (surjectionsWithKernelEquiv N)]
  exact Nat.card_congr
    { toFun := fun f => e.symm.trans f
      invFun := fun a => e.trans a
      left_inv := fun f => LinearEquiv.ext fun x => by simp
      right_inv := fun a => LinearEquiv.ext fun x => by simp }

/-- Surjections with a kernel invariant under a given automorphism are counted
by the invariant kernels of the required quotient dimension, with one target
isomorphism group for each kernel. -/
theorem card_surjectionsWithInvariantKernel [Finite V] [Finite W] (A : V ≃ₗ[K] V) :
    Nat.card {f : V →ₗ[K] W // Function.Surjective f ∧ f.ker.map A.toLinearMap = f.ker} =
      Nat.card {N : Submodule K V // N.map A.toLinearMap = N ∧ Nonempty ((V ⧸ N) ≃ₗ[K] W)} *
        Nat.card (W ≃ₗ[K] W) := by
  classical
  let I := {N : Submodule K V // N.map A.toLinearMap = N ∧ Nonempty ((V ⧸ N) ≃ₗ[K] W)}
  let F (N : I) := {f : V →ₗ[K] W // Function.Surjective f ∧ f.ker = N.val}
  let T := {f : V →ₗ[K] W // Function.Surjective f ∧ f.ker.map A.toLinearMap = f.ker}
  let e : (Σ N : I, F N) ≃ T := Equiv.ofBijective (fun ⟨N,f⟩ =>
    ⟨f.val,f.property.1,by rw [f.property.2]; exact N.property.1⟩) ⟨by
    rintro ⟨N,f⟩ ⟨M,g⟩ h
    have hfg : f.val = g.val := congrArg Subtype.val h
    have hNM : N = M := Subtype.ext (f.property.2.symm.trans (hfg ▸ g.property.2))
    subst M
    exact congrArg (Sigma.mk N) (Subtype.ext hfg), by
    intro f
    let N : I := ⟨f.val.ker,f.property.2,⟨f.val.quotKerEquivOfSurjective f.property.1⟩⟩
    exact ⟨⟨N,⟨f.val,f.property.1,rfl⟩⟩,Subtype.ext rfl⟩⟩
  let : Finite (Submodule K V) := Finite.of_injective (fun N : Submodule K V => (N : Set V))
    SetLike.coe_injective
  let : Fintype I := Fintype.ofFinite _
  let : Finite (V →ₗ[K] W) := Finite.of_injective (fun f : V →ₗ[K] W => (f : V → W))
    DFunLike.coe_injective
  change Nat.card T = Nat.card I * Nat.card (W ≃ₗ[K] W)
  rw [← Nat.card_congr e, Nat.card_sigma]
  have hF (N : I) : Nat.card (F N) = Nat.card (W ≃ₗ[K] W) :=
    card_surjectionsWithKernel N.val N.property.2.some
  simp only [hF, Finset.sum_const, Finset.card_univ, Fintype.card_eq_nat_card, nsmul_eq_mul]
  rfl

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.card_surjectionsWithKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.card_surjectionsWithKernel

/-- info: 'Erdos1160.Higman.card_surjectionsWithInvariantKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.card_surjectionsWithInvariantKernel
