module

public import Erdos1160.SingleActiveExtension

import Mathlib.Tactic.Group

/-!
# An active swap whose square is fixed

If a lift fixes the square of a second lift, their swap lies in the norm
kernel of the second action. In an elementary abelian kernel this is the
fixed subgroup.
-/

@[expose] public section

open GroupExtension

namespace Erdos1160

/-- A swap with a lift whose square is fixed belongs to that lift's fixed
subgroup when the swap value has exponent dividing two. -/
theorem activeSwap_fixed_of_fixed_square {N E Q : Type*} [CommGroup N] [Group E] [Group Q]
    (S : GroupExtension N E Q) (x y : E) (a b : N)
    (ha : x ^ 2 = S.inl a) (hfa : S.conjAct y a = a)
    (hb : y * x = S.inl b * (x * y)) (hb2 : b ^ 2 = 1) :
    S.conjAct x b = b := by
  have hyx : MulAut.conj y x = S.inl b * x := by
    change y * x * y⁻¹ = S.inl b * x
    rw [hb]
    group
  have hfix : MulAut.conj y (x ^ 2) = x ^ 2 := by
    rw [ha]
    change y * S.inl a * y⁻¹ = S.inl a
    rw [← S.inl_conjAct_comm, hfa]
  have hm : S.inl (S.conjAct x b) * x = x * S.inl b := by
    rw [S.inl_conjAct_comm]
    group
  have hs : (S.inl b * x) ^ 2 = S.inl (b * S.conjAct x b) * x ^ 2 := by
    calc
      _ = S.inl b * ((x * S.inl b) * x) := by rw [pow_two]; group
      _ = S.inl b * ((S.inl (S.conjAct x b) * x) * x) := by rw [hm]
      _ = _ := by rw [map_mul, pow_two]; group
  have h := map_pow (MulAut.conj y) x 2
  rw [hfix, hyx, hs] at h
  have he : S.inl (b * S.conjAct x b) = 1 := mul_right_cancel (by simpa only [one_mul] using h.symm)
  have hn := S.inl_injective (he.trans (map_one _).symm)
  have hi : b⁻¹ = b :=
    inv_eq_of_mul_eq_one_left (by simpa only [pow_two] using hb2)
  exact (eq_inv_of_mul_eq_one_right hn).trans hi

end Erdos1160

/-- info: 'Erdos1160.activeSwap_fixed_of_fixed_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.activeSwap_fixed_of_fixed_square
