module

public import Erdos1160.BoundedBinaryKernelBudget
public import Erdos1160.RankSylowKernelCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The cumulative extension budget for bounded kernels and a rank-bounded Sylow quotient -/

@[expose] public section

namespace Erdos1160

private theorem boundedRankSylow_gap {r z : ℕ} (hr : 2 ≤ r) (hr' : r ≤ 54)
    (hz : 1994 ≤ z) :
    (26245:ℝ)+(r:ℝ)+((r^2*z+r*sylowRelatorBudget (z/10) z : ℕ):ℝ) ≤
      higmanExponent (r+z)-higmanExponent (z+1) := by
  have hR : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hR' : (r:ℝ) ≤ 54 := by exact_mod_cast hr'
  have hZ : (1994:ℝ) ≤ z := by exact_mod_cast hz
  have hgap : (2:ℝ)/9*((r:ℝ)-1)*(z:ℝ)^2-z-40 ≤
      higmanExponent (r+z)-higmanExponent (z+1) := by
    have h1 := mul_nonneg (sq_nonneg ((r:ℝ)-2)) (Nat.cast_nonneg (α := ℝ) z)
    have h2 := mul_nonneg (show (0:ℝ)≤r-1 by linarith only [hR]) (sq_nonneg ((r:ℝ)-5/2))
    unfold higmanExponent
    push_cast
    nlinarith only [h1,h2,hR',hZ]
  apply le_trans _ hgap
  let d := z/10
  have hd : d ≤ z := Nat.div_le_self ..
  have hd' : 1 ≤ d := by dsimp [d]; omega
  have hchoose : (d+1).choose 2 ≤ d*d := by
    rw [Nat.choose_two_right,Nat.add_sub_cancel]
    apply Nat.div_le_of_le_mul
    have h := Nat.mul_le_mul_right d (show d+1 ≤ 2*d by omega)
    nlinarith only [h]
  have hrel : sylowRelatorBudget d z ≤ d*z := by
    unfold sylowRelatorBudget
    exact (Nat.add_le_add_right hchoose _).trans_eq (by rw [←Nat.mul_add,Nat.add_sub_of_le hd])
  have hcost : 10*(r*sylowRelatorBudget d z) ≤ r*(z*z) := by
    have h1 := Nat.mul_le_mul_left (10*r) hrel
    have h2 := Nat.mul_le_mul_left (r*z) (Nat.mul_div_le z 10)
    change r*z*(10*d) ≤ _ at h2
    nlinarith only [h1,h2]
  have hcost' : (10:ℝ)*((r:ℝ)*(sylowRelatorBudget d z:ℕ)) ≤ (r:ℝ)*(z*z) := by exact_mod_cast hcost
  have h1 := mul_nonneg (mul_nonneg (show (0:ℝ)≤r-2 by linarith only [hR])
    (show (0:ℝ)≤54-r by linarith only [hR'])) (Nat.cast_nonneg (α := ℝ) z)
  have h2 := mul_nonneg (mul_nonneg (show (0:ℝ)≤11*r-20 by linarith only [hR])
    (show (0:ℝ)≤z-1080 by linarith only [hZ])) (Nat.cast_nonneg (α := ℝ) z)
  have h3 := mul_nonneg (show (0:ℝ)≤r-2 by linarith only [hR]) (Nat.cast_nonneg (α := ℝ) z)
  change _+_+((r^2*z+r*sylowRelatorBudget d z:ℕ):ℝ) ≤ _
  push_cast at hcost' ⊢
  nlinarith only [hcost',h1,h2,h3,hZ,hR']

/-- All quotient types of binary Sylow generator rank at most one tenth of the
remaining order exponent fit the prefix allowance for each bounded kernel exponent. -/
theorem scaled_boundedRankSylowKernelBudget_of_later_power {M C m r z L : ℕ} (hm : 2048 ≤ m) (he : r+z=m)
    (hr : 2≤r) (hr' : r≤54) (hL : L≤2^m)
    (hpower : PowerUpperBound M C) (hC : C≤16) (hM : M≤z+1) :
    (55*L)*(g (2^r)*2^(r^2*z+r*sylowRelatorBudget (z/10) z)*g (2^z)) ≤ g (2^m) := by
  apply scaled_boundedBinaryKernelBudget_of_later_power (by omega) he hr' hL _ hpower hC hM
  simpa only [←he] using boundedRankSylow_gap hr hr' (show 1994 ≤ z by omega)

/-- All quotient types of binary Sylow generator rank at most one tenth of the
remaining order exponent fit the prefix allowance for each bounded kernel exponent. -/
theorem scaled_boundedRankSylowKernelBudget {m r z L : ℕ} (hm : 2048 ≤ m) (he : r+z=m)
    (hr : 2≤r) (hr' : r≤54) (hL : L≤2^m)
    (hp : FiniteCumulative m) (hpower : PowerUpperBound 56 16) :
    (55*L)*(g (2^r)*2^(r^2*z+r*sylowRelatorBudget (z/10) z)*g (2^z)) ≤ g (2^m) := by
  apply scaled_boundedBinaryKernelBudget (by omega) he hr' hL _ hp hpower
  have h := boundedRankSylow_gap hr hr' (show 1994 ≤ z by omega)
  rw [he] at h
  linarith only [h]

end Erdos1160

/-- info: 'Erdos1160.scaled_boundedRankSylowKernelBudget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.scaled_boundedRankSylowKernelBudget

/-- info: 'Erdos1160.scaled_boundedRankSylowKernelBudget_of_later_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.scaled_boundedRankSylowKernelBudget_of_later_power
