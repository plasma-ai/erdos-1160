module

public import Erdos1160.HigmanIntertwinerPolynomial
import Mathlib.FieldTheory.Finiteness

/-!
# Polynomial kernel sizes in the original coordinates

Transposition commutes with evaluating a binary polynomial and preserves
nullity. The finite certificate can therefore count in the original coordinates.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Finset Module

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

private theorem dualMap_pow (T : Module.End (ZMod 2) V) (j : ℕ) :
    (T ^ j).dualMap = T.dualMap ^ j := by
  induction j with
  | zero =>
      simpa only [pow_zero, Module.End.one_eq_id] using
        (LinearMap.dualMap_id (R := ZMod 2) (M₁ := V))
  | succ j ih =>
      calc
        (T ^ (j + 1)).dualMap = ((T ^ j).comp T).dualMap := by
          rw [pow_succ, Module.End.mul_eq_comp]
        _ = T.dualMap.comp (T ^ j).dualMap :=
          (LinearMap.dualMap_comp_dualMap T (T ^ j)).symm
        _ = T.dualMap ^ (j + 1) := by
          rw [ih, pow_succ', Module.End.mul_eq_comp]

/-- Kernels have the same size before and after transposing a binary polynomial. -/
theorem card_dual_power_sum_ker [Finite V] (T : Module.End (ZMod 2) V) (powers : Finset ℕ) :
    Nat.card (LinearMap.ker (∑ j ∈ powers, T.dualMap ^ j)) =
      Nat.card (LinearMap.ker (∑ j ∈ powers, T ^ j)) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Module.Finite (ZMod 2) V := Module.Finite.of_finite
  have hsum : (∑ j ∈ powers, T ^ j).dualMap = ∑ j ∈ powers, T.dualMap ^ j := by
    change Module.Dual.transpose (∑ j ∈ powers, T ^ j) = _
    rw [map_sum]
    exact sum_congr rfl fun j _ => dualMap_pow T j
  rw [← hsum]
  let S : Module.End (ZMod 2) V := ∑ j ∈ powers, T ^ j
  change Nat.card S.dualMap.ker = Nat.card S.ker
  have h₁ := S.dualMap.finrank_range_add_finrank_ker
  have h₂ := S.finrank_range_add_finrank_ker
  rw [LinearMap.finrank_range_dualMap_eq_finrank_range, Subspace.dual_finrank_eq] at h₁
  have hdim : Module.finrank (ZMod 2) S.dualMap.ker = Module.finrank (ZMod 2) S.ker := by
    omega
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := S.dualMap.ker),
    Module.natCard_eq_pow_finrank (K := ZMod 2) (V := S.ker), hdim]

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.card_dual_power_sum_ker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.card_dual_power_sum_ker
