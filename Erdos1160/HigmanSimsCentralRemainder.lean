module

public import Mathlib.GroupTheory.Commutator.Basic

/-!
# Commutators with central correction terms for matched strips
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup
open scoped commutatorElement

/-- The first corrections from two right remainders add independently
when their mutual commutator vanishes and both mixed corrections are central. -/
theorem simsCommutator_mul_central_remainders {G : Type*} [Group G] (x y a b : G)
    (hab : Commute a b) (hay : ⁅a, y⁆ ∈ center G) (hxb : ⁅x, b⁆ ∈ center G) :
    ⁅x * a, y * b⁆ = ⁅x, y⁆ * ⁅a, y⁆ * ⁅x, b⁆ := by
  have hconj (w z : G) (hz : z ∈ center G) : w * z * w⁻¹ = z := by
    rw [mem_center_iff.mp hz w, mul_assoc, mul_inv_cancel, mul_one]
  have ha : ⁅a, y * b⁆ = ⁅a, y⁆ := by
    rw [commutatorElement_mul_right_eq_mul_conj, hab.commutator_eq, mul_one,
      mul_assoc, mul_inv_cancel, mul_one]
  have hx : ⁅x, y * b⁆ = ⁅x, y⁆ * ⁅x, b⁆ := by
    calc
      _ = ⁅x, y⁆ * (y * ⁅x, b⁆ * y⁻¹) := by
        rw [commutatorElement_mul_right_eq_mul_conj]
        simp only [mul_assoc]
      _ = _ := by rw [hconj y _ hxb]
  calc
    _ = x * ⁅a, y * b⁆ * x⁻¹ * ⁅x, y * b⁆ :=
      commutatorElement_mul_left_eq_conj_mul x a (y * b)
    _ = ⁅a, y⁆ * (⁅x, y⁆ * ⁅x, b⁆) := by rw [ha, hconj x _ hay, hx]
    _ = (⁅a, y⁆ * ⁅x, y⁆) * ⁅x, b⁆ := (mul_assoc _ _ _).symm
    _ = _ := congrArg (· * ⁅x, b⁆) ((mem_center_iff.mp hay ⁅x, y⁆).symm)

end Erdos1160.Higman
