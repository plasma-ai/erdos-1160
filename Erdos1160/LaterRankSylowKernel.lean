module

public import Erdos1160.RankSylowKernelSum
public import Erdos1160.LaterPowerBinaryKernelCount
import all Erdos1160.LowRankRelatorGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Low-rank Sylow quotients with a later power bound -/

@[expose] public section

open Finset

namespace Erdos1160

private theorem later_low_rank_relator_gap {r z d b u : ℕ} (hr : 55 ≤ r) (hz : 8*r ≤ z)
    (hd : 8*d ≤ u) (hdb : d ≤ b) (hbu : b ≤ u) (huz : u ≤ z) :
    (r:ℝ)^3/6 + (higmanExponent (z+1)-(z:ℝ)) +
      ((r^2*z+r*((d+1).choose 2+d*(u-b)) : ℕ) : ℝ) +
      9/4*((r:ℝ)+(z:ℝ)) ≤ higmanExponent (r+z) := by
  have hcost := mul_le_mul_of_nonneg_left (low_rank_relator_slots_le hd hdb hbu huz)
    (Nat.cast_nonneg (α := ℝ) r)
  have hR : (55:ℝ) ≤ r := by exact_mod_cast hr
  have hZ : (8:ℝ)*r ≤ z := by exact_mod_cast hz
  let x : ℝ := (r:ℝ)-55
  let y : ℝ := (z:ℝ)-8*r
  have hx : 0 ≤ x := sub_nonneg.mpr hR
  have hy : 0 ≤ y := sub_nonneg.mpr hZ
  have hgap : 0 ≤ (121/1152:ℝ)*y^2*x+711/128*y^2+65/72*y*x^2+13651/144*y*x+
      39719/16*y+11/27*x^3+809/18*x^2+44639/36*x+289/12 := by positivity
  dsimp only [x,y] at hgap
  unfold higmanExponent
  push_cast at hcost ⊢
  nlinarith only [hcost,hgap]

/-- The kernel count uses the elementary cubic estimate. The sharp power
estimate is needed only at the quotient exponent. -/
theorem scaled_gWith_lowRankSylowKernelOrders_le_of_later_power {M C m r z v L : ℕ}
    (hm : r+z=m) (hr : 55 ≤ r) (hz : 8*r ≤ z) (hv : 0<v) (hvz : v ≤ 2^z)
    (hL : 16*L ≤ 2^m) (hp : FinitePointwise m) (hpower : PowerUpperBound M C)
    (hC : C ≤ 16) (hM : M ≤ z+1) :
    L*2^(m+m/4)*gWith (HasBoundedRankSylowKernelOrders (z/8) r v) (2^r*v) ≤ g (2^m) := by
  have hweight : 16*(L*2^(m+m/4)) ≤ 2^(2*m+m/4) := by
    rw [←mul_assoc, show 2*m+m/4=m+(m+m/4) by omega, pow_add 2 m (m+m/4)]
    exact Nat.mul_le_mul_right _ hL
  apply scaled_le_of_binary_kernel_and_later_quotient_bound hr hm (by omega) hv hvz hweight hp hpower hC hM
    (gWith_boundedRankSylowKernelOrders_le hvz (Nat.div_le_self z 8))
  have hquarter : (4:ℝ)*((m/4:ℕ):ℝ) ≤ m := by exact_mod_cast Nat.mul_div_le m 4
  have hbits : ((2*m+m/4 : ℕ):ℝ) ≤ 9/4*(m:ℝ) := by push_cast; linarith
  apply (add_le_add_right hbits _).trans
  simpa only [←hm,sylowRelatorBudget,Nat.cast_add] using
    later_low_rank_relator_gap hr hz (Nat.mul_div_le z 8) (le_refl (z/8)) (Nat.div_le_self z 8) (le_refl z)

end Erdos1160

/-- info: 'Erdos1160.scaled_gWith_lowRankSylowKernelOrders_le_of_later_power' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.scaled_gWith_lowRankSylowKernelOrders_le_of_later_power
