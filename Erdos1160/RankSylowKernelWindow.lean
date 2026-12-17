module

public import Erdos1160.RankSylowKernelCount
public import Erdos1160.LowRankRelatorGap
import all Erdos1160.InductiveSplitKernelWindow
import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A dyadic interval for extensions with a low-rank quotient Sylow subgroup -/

@[expose] public section

open Finset Subgroup

namespace Erdos1160

/-- The fixed-order bound pays for all quotient actions and the rank-bounded Sylow presentation. -/
theorem scaled_gWith_boundedRankSylowKernelOrders_le {m r z v L : ℕ} (hm : r+z=m) (hr : 55 ≤ r)
    (hz : 8*r ≤ z) (hv : 0<v) (hvz : v≤2^z) (hL : 256*L≤2^m)
    (hp : FinitePointwise m) (hpower : PowerUpperBound 56 16) :
    L*2^(2*m)*gWith (HasBoundedRankSylowKernelOrders (z/8) r v) (2^r*v) ≤ g (2^m) := by
  let e := r^2*z+r*sylowRelatorBudget (z/8) z
  have hg : g v ≤ g (2^z) := by
    rcases lt_or_eq_of_le hvz with h | h
    · exact hp z (by omega) (by omega) v hv h
    · rw [h]
  have hcount := (gWith_boundedRankSylowKernelOrders_le (r := r) (D := z/8) hvz (Nat.div_le_self ..)).trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hg))
  let C := gWith (HasBoundedRankSylowKernelOrders (z/8) r v) (2^r*v)
  have hcount' : (C:ℝ) ≤ (16*(2:ℝ)^(higmanExponent (r+1)-(r:ℝ)))*
      ((16*(2:ℝ)^(higmanExponent (z+1)-(z:ℝ)))*2^e) := by
    apply (show (C:ℝ) ≤ (g (2^r):ℝ)*((g (2^z):ℝ)*2^e) by exact_mod_cast hcount).trans
    exact mul_le_mul_of_nonneg (hpower r (by omega))
      (mul_le_mul_of_nonneg_right (hpower z (by omega)) (by positivity))
      (by positivity) (by positivity)
  have hL' : (256:ℝ)*L ≤ (2:ℝ)^m := by exact_mod_cast hL
  have hrow : (L:ℝ)*2^(2*m)*(C:ℝ) ≤ g (2^m) := by
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left hcount' (by positivity)
      _ = (256*(L:ℝ))*2^(2*m)*(2:ℝ)^(higmanExponent (r+1)-(r:ℝ))*
        2^(higmanExponent (z+1)-(z:ℝ))*2^e := by ring
      _ ≤ (2:ℝ)^m*2^(2*m)*(2:ℝ)^(higmanExponent (r+1)-(r:ℝ))*
        2^(higmanExponent (z+1)-(z:ℝ))*2^e := by gcongr
      _ = (2:ℝ)^(higmanExponent (r+1)-(r:ℝ)+(higmanExponent (z+1)-(z:ℝ))+e+3*m) := by
        simp only [← Real.rpow_natCast (2:ℝ),← Real.rpow_add (by norm_num : 0 < (2:ℝ))]
        congr 1
        push_cast
        ring
      _ ≤ (2:ℝ)^higmanExponent m := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        simpa only [←hm,e,sylowRelatorBudget,Nat.cast_add] using
          low_rank_sylow_relator_gap hr hz (Nat.mul_div_le z 8) (le_refl (z/8)) (Nat.div_le_self z 8) (le_refl z)
      _ ≤ _ := higman_lower_bound (by omega)
  exact_mod_cast hrow

end Erdos1160

/-- info: 'Erdos1160.scaled_gWith_boundedRankSylowKernelOrders_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.scaled_gWith_boundedRankSylowKernelOrders_le
