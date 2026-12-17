module

public import Erdos1160.Hypotheses
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The extension budget for a low-rank Sylow quotient -/

public section

namespace Erdos1160

private theorem low_rank_relator_slots_le {d b u z : ℕ}
    (hd : 8*d ≤ u) (hdb : d ≤ b) (hbu : b ≤ u) (huz : u ≤ z) :
    (((d+1).choose 2+d*(u-b) : ℕ) : ℝ) ≤ (15:ℝ)/128*(z:ℝ)^2+(z:ℝ)/16 := by
  have hdz : (8:ℝ)*d ≤ z := by exact_mod_cast hd.trans huz
  have hdiff : (((u-b : ℕ) : ℝ)) ≤ (z:ℝ)-d := by
    rw [Nat.cast_sub hbu]
    have h₁ : (d:ℝ) ≤ b := by exact_mod_cast hdb
    have h₂ : (u:ℝ) ≤ z := by exact_mod_cast huz
    linarith
  have hprod := mul_le_mul_of_nonneg_left hdiff (Nat.cast_nonneg (α := ℝ) d)
  have hfact := mul_nonneg (sub_nonneg.mpr hdz)
    (show (0:ℝ) ≤ 15*(z:ℝ)-8*(d:ℝ)+8 by linarith only [hdz,Nat.cast_nonneg (α := ℝ) z])
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_choose_two]
  push_cast
  nlinarith only [hprod,hfact]

/-- The sharp dyadic bounds for the kernel and quotient pay for their action,
the lifted presentation relators, and three factors of the cutoff order. -/
theorem low_rank_sylow_relator_gap {r z d b u : ℕ} (hr : 55 ≤ r) (hz : 8*r ≤ z)
    (hd : 8*d ≤ u) (hdb : d ≤ b) (hbu : b ≤ u) (huz : u ≤ z) :
    higmanExponent (r+1)-(r:ℝ)+(higmanExponent (z+1)-(z:ℝ))+
      ((r^2*z+r*((d+1).choose 2+d*(u-b)) : ℕ) : ℝ)+3*(r+z) ≤ higmanExponent (r+z) := by
  have hR : (55:ℝ) ≤ r := by exact_mod_cast hr
  have hZ : (8:ℝ)*r ≤ z := by exact_mod_cast hz
  have znonneg := Nat.cast_nonneg (α := ℝ) z
  have rnonneg := Nat.cast_nonneg (α := ℝ) r
  have hcost := mul_le_mul_of_nonneg_left (low_rank_relator_slots_le hd hdb hbu huz) rnonneg
  have h₁ := mul_nonneg (mul_nonneg rnonneg znonneg) (sub_nonneg.mpr hZ)
  have h₂ := mul_nonneg (sub_nonneg.mpr hZ) (show (0:ℝ) ≤ (z:ℝ)+8*r by positivity)
  have h₃ := mul_nonneg znonneg (sub_nonneg.mpr hZ)
  have h₄ := mul_nonneg (sub_nonneg.mpr hR) (sq_nonneg (z:ℝ))
  have h₅ := mul_nonneg znonneg (show (0:ℝ) ≤ (z:ℝ)-440 by linarith only [hR,hZ])
  unfold higmanExponent
  push_cast at hcost ⊢
  nlinarith only [hcost,hR,hZ,h₁,h₂,h₃,h₄,h₅,znonneg]

end Erdos1160

/-- info: 'Erdos1160.low_rank_sylow_relator_gap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.low_rank_sylow_relator_gap
