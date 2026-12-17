module

public import Mathlib.GroupTheory.GroupExtension.Defs
import Mathlib.Tactic.Group

/-!
# Collecting three lifts over an abelian kernel
-/

@[expose] public section

open GroupExtension

namespace Erdos1160

/-- The two collections of three lifts give the same swap coefficient. -/
theorem extension_triple_swap {N E Q : Type*} [CommGroup N] [Group E] [Group Q]
    (S : GroupExtension N E Q) (x y z : E) (a b c : N)
    (ha : y * x = S.inl a * (x * y))
    (hb : z * x = S.inl b * (x * z))
    (hc : z * y = S.inl c * (y * z)) :
    c * S.conjAct y b * a = S.conjAct z a * b * S.conjAct x c := by
  have hmove (g : E) (k : N) : g * S.inl k = S.inl (S.conjAct g k) * g := by
    rw [S.inl_conjAct_comm]
    group
  have hl : z * y * x = S.inl (c * S.conjAct y b * a) * (x * y * z) := by
    calc
      z * y * x = S.inl c * (y * (z * x)) := by rw [hc]; group
      _ = S.inl c * ((y * S.inl b) * (x * z)) := by rw [hb]; group
      _ = S.inl c * S.inl (S.conjAct y b) * ((y * x) * z) := by rw [hmove]; group
      _ = S.inl (c * S.conjAct y b * a) * (x * y * z) := by rw [ha, map_mul, map_mul]; group
  have hr : z * y * x = S.inl (S.conjAct z a * b * S.conjAct x c) * (x * y * z) := by
    calc
      z * y * x = (z * S.inl a) * (x * y) := by rw [mul_assoc, ha]; group
      _ = S.inl (S.conjAct z a) * ((z * x) * y) := by rw [hmove z a]; group
      _ = S.inl (S.conjAct z a) * S.inl b * (x * (z * y)) := by rw [hb]; group
      _ = S.inl (S.conjAct z a) * S.inl b * ((x * S.inl c) * (y * z)) := by rw [hc]; group
      _ = S.inl (S.conjAct z a * b * S.conjAct x c) * (x * y * z) := by
        rw [hmove x c, map_mul, map_mul]
        group
  exact S.inl_injective (mul_right_cancel (hl.symm.trans hr))

/-- The deviation of a square coefficient is in the norm image of the
action of the lift being squared. -/
theorem extension_square_norm_deviation_of_swap {N E Q : Type*}
    [CommGroup N] [Group E] [CommGroup Q] (S : GroupExtension N E Q)
    (x y : E) (s b : N) (hs : x ^ 2 = S.inl s) (hb : y * x = S.inl b * (x * y)) :
    S.conjAct y s * s⁻¹ = b * S.conjAct x b := by
  have hyx : MulAut.conj y x = S.inl b * x := by
    change y * x * y⁻¹ = S.inl b * x
    rw [hb]
    group
  have hys : MulAut.conj y (x ^ 2) = S.inl (S.conjAct y s) := by
    rw [hs, S.inl_conjAct_comm]
    rfl
  have hm : S.inl (S.conjAct x b) * x = x * S.inl b := by
    rw [S.inl_conjAct_comm]
    group
  have hbs : (S.inl b * x) ^ 2 = S.inl (b * S.conjAct x b) * x ^ 2 := by
    calc
      _ = S.inl b * ((x * S.inl b) * x) := by rw [pow_two]; group
      _ = S.inl b * ((S.inl (S.conjAct x b) * x) * x) := by rw [hm]
      _ = _ := by rw [map_mul, pow_two]; group
  have h := map_pow (MulAut.conj y) x 2
  rw [hys, hyx, hbs, hs, ← map_mul] at h
  have he := S.inl_injective h
  rw [he, mul_inv_cancel_right]

end Erdos1160

/-- info: 'Erdos1160.extension_triple_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.extension_triple_swap
