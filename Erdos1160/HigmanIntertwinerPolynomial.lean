module

public import Erdos1160.HigmanIntertwinerCount
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Encoding intertwiners by generators of the target dual

A linear intertwiner is determined by its transpose on generators for the
target dual action. Each image must satisfy the corresponding polynomial
relation for the source dual action.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Finset Module

variable {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V]
  [AddCommGroup W] [Module (ZMod 2) W]

/-- A change of target basis transfers intertwiners to the representative
target action by composing with the inverse change of basis. -/
theorem card_intertwiners_le_of_target_equiv [Finite V] [Finite W]
    (A : Module.End (ZMod 2) V) {B B' : Module.End (ZMod 2) W}
    (e : W ≃ₗ[ZMod 2] W) (he : ∀ x, B' (e x) = e (B x)) :
    Nat.card {f : V →ₗ[ZMod 2] W // ∀ x, B' (f x) = f (A x)} ≤
      Nat.card {f : V →ₗ[ZMod 2] W // ∀ x, B (f x) = f (A x)} := by
  let X := {f : V →ₗ[ZMod 2] W // ∀ x, B' (f x) = f (A x)}
  let Y := {f : V →ₗ[ZMod 2] W // ∀ x, B (f x) = f (A x)}
  let : Finite (V →ₗ[ZMod 2] W) :=
    Finite.of_injective (fun f : V →ₗ[ZMod 2] W => (f : V → W)) DFunLike.coe_injective
  let encode (f : X) : Y := ⟨e.symm.toLinearMap.comp f.val, by
    intro x
    change B (e.symm (f.val x)) = e.symm (f.val (A x))
    apply e.injective
    rw [← he, e.apply_symm_apply, e.apply_symm_apply]
    exact f.property x⟩
  exact Nat.card_le_card_of_injective encode fun f g h => by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    exact e.symm.injective (congrArg (fun z : Y => z.val x) h)

/-- Conjugating the target additive automorphism preserves the intertwiner bound. -/
theorem card_intertwiners_le_of_target_conj [Finite V] [Finite W]
    (A : Module.End (ZMod 2) V) (C R : AddAut W) :
    Nat.card {f : V →ₗ[ZMod 2] W // ∀ x, (C + R - C) (f x) = f (A x)} ≤
      Nat.card {f : V →ₗ[ZMod 2] W // ∀ x, R (f x) = f (A x)} := by
  let e := LinearEquiv.ofBijective (C.toAddMonoidHom.toZModLinearMap 2) C.bijective
  refine card_intertwiners_le_of_target_equiv A
    (B := R.toAddMonoidHom.toZModLinearMap 2)
    (B' := (C + R - C).toAddMonoidHom.toZModLinearMap 2) e ?_
  intro x
  rw [sub_eq_add_neg]
  change C (R (C.symm (C x))) = C (R x)
  rw [C.symm_apply_apply]

private theorem dualMap_apply_power_of_intertwines
    (A : Module.End (ZMod 2) V) (B : Module.End (ZMod 2) W)
    (f : V →ₗ[ZMod 2] W) (hf : ∀ x, B (f x) = f (A x))
    (j : ℕ) (ℓ : Dual (ZMod 2) W) :
    f.dualMap ((B.dualMap ^ j) ℓ) = (A.dualMap ^ j) (f.dualMap ℓ) := by
  have hstep (u : Dual (ZMod 2) W) : f.dualMap (B.dualMap u) = A.dualMap (f.dualMap u) :=
    LinearMap.ext fun x => congrArg u (hf x)
  induction j with
  | zero =>
      simp only [pow_zero, Module.End.one_apply]
  | succ j ih =>
      simp only [pow_succ', Module.End.mul_apply]
      rw [hstep, ih]

/-- For each target dual generator, its intertwiner image lies in the kernel
of the same polynomial in the source dual action. -/
theorem card_intertwiners_le_dual_power_kernel_product [Finite V] [Finite W]
    {I : Type*} [Fintype I] (A : Module.End (ZMod 2) V) (B : Module.End (ZMod 2) W)
    (seed : I → Dual (ZMod 2) W) (width : I → ℕ) (powers : I → Finset ℕ)
    (hspan : Submodule.span (ZMod 2)
      (Set.range (fun p : Σ i, Fin (width i) => (B.dualMap ^ p.2.val) (seed p.1))) = ⊤)
    (hann : ∀ i, (∑ j ∈ powers i, B.dualMap ^ j) (seed i) = 0) :
    Nat.card {f : V →ₗ[ZMod 2] W // ∀ x, B (f x) = f (A x)} ≤
      ∏ i, Nat.card (LinearMap.ker (∑ j ∈ powers i, A.dualMap ^ j)) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Module.Finite (ZMod 2) W := Module.Finite.of_finite
  let : Finite (Dual (ZMod 2) V) :=
    Finite.of_injective (fun ℓ : Dual (ZMod 2) V => (ℓ : V → ZMod 2))
      DFunLike.coe_injective
  let X := {f : V →ₗ[ZMod 2] W // ∀ x, B (f x) = f (A x)}
  let K (i : I) := LinearMap.ker (∑ j ∈ powers i, A.dualMap ^ j)
  let encode (f : X) (i : I) : K i := by
    refine ⟨f.val.dualMap (seed i), LinearMap.mem_ker.mpr ?_⟩
    change (∑ j ∈ powers i, A.dualMap ^ j) (f.val.dualMap (seed i)) = 0
    rw [LinearMap.sum_apply]
    simp_rw [← dualMap_apply_power_of_intertwines A B f.val f.property]
    rw [← map_sum, ← LinearMap.sum_apply, hann i, map_zero]
  have hencode : Function.Injective encode := by
    intro f g h
    apply Subtype.ext
    have hdual : f.val.dualMap = g.val.dualMap := by
      apply LinearMap.ext_on_range hspan
      rintro ⟨i, j⟩
      change f.val.dualMap ((B.dualMap ^ j.val) (seed i)) =
        g.val.dualMap ((B.dualMap ^ j.val) (seed i))
      rw [dualMap_apply_power_of_intertwines A B f.val f.property,
        dualMap_apply_power_of_intertwines A B g.val g.property]
      have hseed : f.val.dualMap (seed i) = g.val.dualMap (seed i) :=
        congrArg (fun a : ∀ i, K i => (a i).val) h
      rw [hseed]
    exact (Module.dualMap_dualMap_eq_iff (ZMod 2) V).mp
      (congrArg (fun T : Dual (ZMod 2) W →ₗ[ZMod 2] Dual (ZMod 2) V => T.dualMap) hdual)
  calc
    _ ≤ Nat.card ((i : I) → K i) := Nat.card_le_card_of_injective encode hencode
    _ = _ := Nat.card_pi

/-- The dual polynomial kernels bound the fixed spanning-family count for
a given pair of coordinate changes. -/
theorem card_spanningFixedBy_le_dual_power_kernel_product {d k : ℕ}
    (g : BinaryCoordinateChange d k) {I : Type*} [Fintype I]
    (seed : I → Dual (ZMod 2) (Fin k → ZMod 2)) (width : I → ℕ) (powers : I → Finset ℕ)
    (hspan : let B := g.toAdd.2.toAddMonoidHom.toZModLinearMap 2
      Submodule.span (ZMod 2)
        (Set.range (fun p : Σ i, Fin (width i) => (B.dualMap ^ p.2.val) (seed p.1))) = ⊤)
    (hann : let B := g.toAdd.2.toAddMonoidHom.toZModLinearMap 2
      ∀ i, (∑ j ∈ powers i, B.dualMap ^ j) (seed i) = 0) :
    Nat.card (MulAction.fixedBy (SpanningFamily d k) g) ≤
      ∏ i, Nat.card (LinearMap.ker
        (∑ j ∈ powers i, ((quadraticCoordinateEquiv g.toAdd.1).toLinearMap.dualMap) ^ j)) :=
  (card_spanningFixedBy_le_card_intertwiners g).trans
    (card_intertwiners_le_dual_power_kernel_product (quadraticCoordinateEquiv g.toAdd.1).toLinearMap
      (g.toAdd.2.toAddMonoidHom.toZModLinearMap 2) seed width powers hspan hann)

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.card_spanningFixedBy_le_dual_power_kernel_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.card_spanningFixedBy_le_dual_power_kernel_product
