module

public import Erdos1160.FrattiniAutomorphism
public import Erdos1160.FrattiniCoordinates
public import Mathlib.GroupTheory.GroupExtension.Defs

/-!
# The Frattini action of a lift of an involution

The square of a lift lies in the kernel. Its action on the Frattini
quotient is trivial because that quotient is abelian.
-/

@[expose] public section

namespace Erdos1160

private theorem extension_conjAct_inl {P E Q : Type*} [Group P] [Group E] [Group Q]
    (S : GroupExtension P E Q) (p : P) :
    S.conjAct (S.inl p) = MulAut.conj p := by
  ext x
  apply S.inl_injective
  rw [GroupExtension.inl_conjAct_comm, MulAut.conj_apply, map_mul, map_mul, map_inv]

private theorem frattiniQuotientMulAut_conj_eq_one {P : Type*} [Group P] [Finite P]
    (hP : IsPGroup 2 P) (p : P) :
    frattiniQuotientMulAut P (MulAut.conj p) = 1 := by
  obtain ⟨e⟩ := frattini_binary_coordinates hP
  ext q
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (frattini P) q
  apply e.injective
  change e (QuotientGroup.mk' (frattini P) (p * x * p⁻¹)) = e (QuotientGroup.mk' (frattini P) x)
  simp only [map_mul, map_inv, mul_assoc, mul_inv_cancel_comm_assoc]

/-- The action of an involution lift squares to the identity on the
Frattini quotient of a finite 2-group kernel. -/
theorem frattiniQuotientMulAut_extension_lift_sq_eq_one {P E Q : Type*}
    [Group P] [Finite P] [Group E] [Group Q] (hP : IsPGroup 2 P)
    (S : GroupExtension P E Q) {x : E} (hx : S.rightHom x ^ 2 = 1) :
    (frattiniQuotientMulAut P (S.conjAct x)) ^ 2 = 1 := by
  have hmem : x ^ 2 ∈ S.rightHom.ker := MonoidHom.mem_ker.mpr ((map_pow _ _ _).trans hx)
  rw [← S.range_inl_eq_ker_rightHom, MonoidHom.mem_range] at hmem
  obtain ⟨p, hp⟩ := hmem
  rw [← map_pow, ← map_pow, ← hp, extension_conjAct_inl, frattiniQuotientMulAut_conj_eq_one hP]

end Erdos1160

/-- info: 'Erdos1160.frattiniQuotientMulAut_extension_lift_sq_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.frattiniQuotientMulAut_extension_lift_sq_eq_one
