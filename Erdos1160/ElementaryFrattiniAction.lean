module

public import Erdos1160.FrattiniAutomorphism
public import Erdos1160.FrattiniQuotientStructure

/-!
# Automorphisms of a central elementary Frattini subgroup

An automorphism trivial on the Frattini quotient fixes squares. The
central subgroup of fixed elements therefore contains the Frattini subgroup.
-/

@[expose] public section

open Subgroup

namespace Erdos1160

/-- Acting trivially on the Frattini quotient fixes the central elementary
Frattini subgroup pointwise. -/
theorem mulAut_apply_eq_self_of_central_elementary_frattini
    {N : Type*} [Group N] [Finite N] (hN : IsPGroup 2 N)
    (hZ : frattini N ≤ center N) (hsq : ∀ x ∈ frattini N, x ^ 2 = 1)
    (a : MulAut N) (ha : frattiniQuotientMulAut N a = 1)
    (x : N) (hx : x ∈ frattini N) : a x = x := by
  let F := a.toMonoidHom.eqLocus (MonoidHom.id N) ⊓ center N
  let : F.Normal := normal_of_le_center inf_le_right
  have hF (y : N) : y ^ 2 ∈ F := by
    have hΦ : y ^ 2 ∈ frattini N := exponentTwoLayer_top_eq_frattini hN ▸
      square_mem_exponentTwoLayer (mem_top y)
    refine ⟨?_, hZ hΦ⟩
    change a (y ^ 2) = y ^ 2
    have hq : (QuotientGroup.mk (a y) : N ⧸ frattini N) = QuotientGroup.mk y :=
      DFunLike.congr_fun ha (QuotientGroup.mk y)
    have hδ := QuotientGroup.eq_iff_div_mem.mp hq
    have hcomm : Commute (a y / y) y := (mem_center_iff.mp (hZ hδ) y).symm
    rw [map_pow, ← div_mul_cancel (a y) y, hcomm.mul_pow, hsq _ hδ, one_mul]
  let q := QuotientGroup.mk' F
  have hq (y : N) : q y ^ 2 = 1 :=
    (map_pow q y 2).symm.trans ((QuotientGroup.eq_one_iff _).mpr (hF y))
  have hinv (y : N) : (q y)⁻¹ = q y :=
    (eq_inv_of_mul_eq_one_left (by simpa only [pow_two] using hq y)).symm
  have hcomm (y z : N) : Commute (q y) (q z) := by
    have h := hinv (y * z)
    rw [map_mul, mul_inv_rev, hinv, hinv] at h
    exact h.symm
  have hle := exponentTwoLayer_top_le_ker q hcomm hq
  rw [exponentTwoLayer_top_eq_frattini hN, QuotientGroup.ker_mk'] at hle
  exact (hle hx).1

end Erdos1160

/-- info: 'Erdos1160.mulAut_apply_eq_self_of_central_elementary_frattini' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mulAut_apply_eq_self_of_central_elementary_frattini
