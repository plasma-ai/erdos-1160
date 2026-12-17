module

public import Erdos1160.HigmanInvariantConvolution
public import Erdos1160.HigmanInvariantKernelCount
import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open scoped BigOperators

/-- Bound each fixed-kernel term in the quadratic-coordinate Burnside sum
by the Gaussian convolution indexed by the quotient dimension. -/
theorem card_invariantQuadraticKernel_le_gauss_sum (d k : ℕ)
    (A : AddAut (Fin d → ZMod 2)) :
    let D := d * (d + 1) / 2
    let rho := Module.finrank (ZMod 2)
      ((quadraticCoordinateEquiv A).toLinearMap - LinearMap.id).range
    Nat.card (InvariantQuadraticKernel d k A) ≤
      ∑ w : Fin (k + 1), gaussCard rho w * gaussCard (D - rho) (k - w) := by
  classical
  let V := Idx d → ZMod 2
  let V' := Module.Dual (ZMod 2) V
  let P := quadraticCoordinateEquiv A
  let T := P.toLinearMap - LinearMap.id
  let D := d * (d + 1) / 2
  have hD : Module.finrank (ZMod 2) V' = D := by
    rw [Subspace.dual_finrank_eq, Module.finrank_fintype_fun_eq_card, card_idx]
  let e (N : InvariantQuadraticKernel d k A) : InvariantSubspace T.dualMap k :=
    ⟨N.val.dualAnnihilator, by
      rw [← (Subspace.quotEquivAnnihilator N.val).finrank_eq, N.property.2.some.finrank_eq,
        Module.finrank_fintype_fun_eq_card, Fintype.card_fin], by
      have hN : N.val ≤ N.val.comap T := by
        intro x hx
        change P x - x ∈ N.val
        exact N.val.sub_mem (N.property.1.le ⟨x, hx, rfl⟩) hx
      exact (N.val.dualAnnihilator_map_dualMap_le T).trans
        (Subspace.dualAnnihilator_le_dualAnnihilator_iff.mpr hN)⟩
  let : Finite V' := Finite.of_injective (fun f : V' => (f : V → ZMod 2))
    DFunLike.coe_injective
  let : Finite (Submodule (ZMod 2) V') :=
    Finite.of_injective (fun N : Submodule (ZMod 2) V' => (N : Set V'))
      SetLike.coe_injective
  have he : Function.Injective e := fun _ _ h => Subtype.ext
    (Subspace.dualAnnihilator_inj.mp (congrArg (fun S : InvariantSubspace T.dualMap k => S.val) h))
  refine (Nat.card_le_card_of_injective e he).trans ?_
  have h := card_invariantSubspace_le_gauss_sum T.dualMap k
  rwa [hD, LinearMap.finrank_range_dualMap_eq_finrank_range] at h

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.card_invariantQuadraticKernel_le_gauss_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.card_invariantQuadraticKernel_le_gauss_sum
