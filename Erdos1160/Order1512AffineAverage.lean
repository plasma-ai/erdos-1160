module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Data.ZMod.Basic

@[expose] public section

open scoped BigOperators

namespace Erdos1160

/-- Averaging the coordinate tuple obtained by moving the zero origins yields
an invariant choice of origins for the order-six complement. -/
theorem exists_order1512_affine_origins {L : Type*} [Group L] [Fintype L]
    (hL : Fintype.card L = 6) (s : L → Equiv.Perm (Fin 5))
    (a : L → ZMod 7) (b v : L → Fin 5 → ZMod 7)
    (hv : ∀ (g h : L) (i : Fin 5), v (g * h) (s g i) = a g * v h i + b g i) :
    ∃ w : Fin 5 → ZMod 7, ∀ (g : L) (i : Fin 5), w (s g i) = a g * w i + b g i := by
  classical
  let w (i : Fin 5) := (6 : ZMod 7) * ∑ h : L, v h i
  refine ⟨w, fun g i => ?_⟩
  have hsum : (∑ h : L, v h (s g i)) = a g * (∑ h : L, v h i) + 6 * b g i := by
    calc
      (∑ h : L, v h (s g i)) = ∑ h : L, v (g * h) (s g i) :=
        (Equiv.sum_comp (Equiv.mulLeft g) (fun h : L => v h (s g i))).symm
      _ = _ := by
        simp only [hv, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hL,
          nsmul_eq_mul, Nat.cast_ofNat]
        rw [Finset.mul_sum]
  have h6 : (6 : ZMod 7) * 6 = 1 := by decide
  dsimp only [w]
  rw [hsum, mul_add, mul_left_comm (6 : ZMod 7) (a g), ← mul_assoc (6 : ZMod 7) (6 : ZMod 7),
    h6, one_mul]

end Erdos1160
