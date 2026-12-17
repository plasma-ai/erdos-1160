module

public import Erdos1160.SmallCenterKernelCount
import all Erdos1160.InductiveSplitKernelWindow
import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A dyadic interval for nonsplit extensions with small kernel center -/

@[expose] public section

open Finset Subgroup

namespace Erdos1160

private theorem smallCenterKernel_gap {r c z : ℕ} (hr : 55 ≤ r) (hz : 8*r ≤ z) (hc : 8*c ≤ r) :
    (2:ℝ)/27*((r:ℝ)^3+(z:ℝ)^3)+((r^2*z+c*(z+1).choose 2 : ℕ):ℝ)+3*(r+z) ≤
      higmanExponent (r+z) := by
  have hR : (55:ℝ) ≤ r := by exact_mod_cast hr
  have hZ : 8*(r:ℝ) ≤ z := by exact_mod_cast hz
  have hC : 8*(c:ℝ) ≤ r := by exact_mod_cast hc
  have he : 2*(z+1).choose 2 ≤ (z+1)*z := by
    rw [Nat.choose_two_right,Nat.add_sub_cancel]
    exact Nat.mul_div_le _ _
  have hdef : (c:ℝ)*(2*((z+1).choose 2:ℕ)) ≤ (c:ℝ)*((z+1)*z) := by
    exact_mod_cast Nat.mul_le_mul_left c he
  have h1 := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) r) (Nat.cast_nonneg (α := ℝ) z))
    (sub_nonneg.mpr hZ)
  have h2 := mul_nonneg (sub_nonneg.mpr hR) (sq_nonneg (z:ℝ))
  have h3 := mul_nonneg (show (0:ℝ) ≤ z-100 by linarith only [hR,hZ]) (Nat.cast_nonneg (α := ℝ) z)
  have h4 := mul_nonneg (sub_nonneg.mpr hZ) (show (0:ℝ) ≤ 17*z+8*r by positivity)
  have h5 := mul_nonneg (sub_nonneg.mpr hC) (sq_nonneg (z:ℝ))
  have h6 := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) c) (Nat.cast_nonneg (α := ℝ) z))
    (show (0:ℝ) ≤ z-3 by linarith only [hR,hZ])
  have h7 := mul_nonneg (sq_nonneg (r:ℝ)) (Nat.cast_nonneg (α := ℝ) z)
  unfold higmanExponent
  push_cast at hdef ⊢
  nlinarith only [h1,h2,h3,h4,h5,h6,h7,hdef,hR,hZ]

/-- The fixed-order bound pays for all action and central defect data. -/
theorem scaled_gWith_smallCenterKernelOrders_le {m r c z v L : ℕ} (hm : r+z=m) (hr : 55 ≤ r)
    (hz : 8*r ≤ z) (hc : 8*c ≤ r) (hv : 0<v) (hvz : v≤2^z) (hL : 256*L≤2^m)
    (hp : FinitePointwise m) (hpower : PowerUpperBound 56 16) :
    L*2^(2*m)*gWith (HasSmallCenterKernelOrders r c v) (2^r*v) ≤ g (2^m) := by
  let e := r^2*z+c*(z+1).choose 2
  have hg : g v ≤ g (2^z) := by
    rcases lt_or_eq_of_le hvz with h | h
    · exact hp z (by omega) (by omega) v hv h
    · rw [h]
  have hcount := (gWith_smallCenterKernelOrders_le (r := r) (c := c) hvz).trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hg))
  let C := gWith (HasSmallCenterKernelOrders r c v) (2^r*v)
  have hcount' : (C:ℝ) ≤ (16*(2:ℝ)^((2:ℝ)/27*(r:ℝ)^3))*
      ((16*(2:ℝ)^((2:ℝ)/27*(z:ℝ)^3))*2^e) := by
    apply (show (C:ℝ) ≤ (g (2^r):ℝ)*((g (2^z):ℝ)*2^e) by exact_mod_cast hcount).trans
    exact mul_le_mul_of_nonneg (g_two_pow_le_split_cubic hr hpower)
      (mul_le_mul_of_nonneg_right (g_two_pow_le_split_cubic (by omega) hpower) (by positivity))
      (by positivity) (by positivity)
  have hL' : (256:ℝ)*L ≤ (2:ℝ)^m := by exact_mod_cast hL
  have hrow : (L:ℝ)*2^(2*m)*(C:ℝ) ≤ g (2^m) := by
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left hcount' (by positivity)
      _ = (256*(L:ℝ))*2^(2*m)*(2:ℝ)^((2:ℝ)/27*(r:ℝ)^3)*
        2^((2:ℝ)/27*(z:ℝ)^3)*2^e := by ring
      _ ≤ (2:ℝ)^m*2^(2*m)*(2:ℝ)^((2:ℝ)/27*(r:ℝ)^3)*
        2^((2:ℝ)/27*(z:ℝ)^3)*2^e := by gcongr
      _ = (2:ℝ)^((2:ℝ)/27*((r:ℝ)^3+(z:ℝ)^3)+e+3*m) := by
        simp only [← Real.rpow_natCast (2:ℝ),← Real.rpow_add (by norm_num : 0 < (2:ℝ))]
        congr 1
        push_cast
        ring
      _ ≤ (2:ℝ)^higmanExponent m := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        simpa [←hm,e] using smallCenterKernel_gap hr hz hc
      _ ≤ _ := higman_lower_bound (by omega)
  exact_mod_cast hrow

end Erdos1160

/-- info: 'Erdos1160.scaled_gWith_smallCenterKernelOrders_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.scaled_gWith_smallCenterKernelOrders_le
