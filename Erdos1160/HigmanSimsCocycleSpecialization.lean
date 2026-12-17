module

public import Mathlib.Algebra.Lie.Cochain

/-!
# Specializing the excess cocycle to a Sims core triple
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open LieModule.Cohomology

/-- When the core-pair differences vanish, the cocycle on a core triple
reduces to the cyclic relation needed for mixed bracket recovery. -/
theorem simsMixed_cyclic_of_twoCocycle {R L M : Type*} [CommRing R]
    [LieRing L] [LieAlgebra R L] [AddCommGroup M] [Module R M]
    [LieRingModule L M] [LieModule R L M] (δ : twoCochain R L M)
    (hδ : δ ∈ twoCocycle R L M) (x y z : L)
    (hxy : δ x y = 0) (hxz : δ x z = 0) (hyz : δ y z = 0) :
    δ ⁅x, y⁆ z + δ ⁅y, z⁆ x + δ ⁅z, x⁆ y = 0 := by
  have hzero := (mem_twoCocycle_iff R L M δ).mp hδ
  have h := congrArg (fun f : L →ₗ[R] L →ₗ[R] L →ₗ[R] M => f x y z) hzero
  have hneg : δ ⁅x, z⁆ y = - δ ⁅z, x⁆ y := by
    rw [← lie_skew x z, map_neg, LinearMap.neg_apply]
  simp only [d₂₃_apply, LinearMap.zero_apply, hxy, hxz, hyz, lie_zero, sub_zero, add_zero,
    hneg] at h
  apply neg_eq_zero.mp
  convert h using 1
  abel

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.simsMixed_cyclic_of_twoCocycle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.simsMixed_cyclic_of_twoCocycle
