module

public import Erdos1160.SmallCenterKernelCount
public import Erdos1160.BoundedBinaryKernelBudget
import Erdos1160.BoundedKernelGap
import Mathlib.Tactic.Linarith

/-! # The extension budget for bounded binary kernels with small center -/

@[expose] public section

namespace Erdos1160

/-- A single prefix comparison on all quotient orders suffices for each bounded kernel
exponent. The factor 55 reserves the entire finite sum over those exponents. -/
theorem scaled_boundedSmallCenterKernelBudget_of_later_power_of_40430_le {M C m r c z L : ℕ} (hm : 40430 ≤ m) (he : r+z=m)
    (hr : 4≤r) (hr' : r≤54) (hc : 9*c < 4*(r-1)) (hL : L≤2^m)
    (hpower : PowerUpperBound M C) (hC : C≤16) (hM : M≤z+1) :
    (55*L)*(g (2^r)*2^(r^2*z+c*(z+1).choose 2)*g (2^z)) ≤ g (2^m) := by
  apply scaled_boundedBinaryKernelBudget_of_later_power (by omega) he hr' hL _ hpower hC hM
  simpa only [←he] using boundedSmallCenter_higman_gap hr hr' hc (show 40430 ≤ r+z by omega)

theorem scaled_boundedSmallCenterKernelBudget_of_later_power_of_60054_le {M C m r c z L : ℕ} (hm : 60054 ≤ m) (he : r+z=m)
    (hr : 4≤r) (hr' : r≤54) (hc : 9*c < 4*(r-1)) (hL : L≤2^m)
    (hpower : PowerUpperBound M C) (hC : C≤16) (hM : M≤z+1) :
    (55*L)*(g (2^r)*2^(r^2*z+c*(z+1).choose 2)*g (2^z)) ≤ g (2^m) :=
  scaled_boundedSmallCenterKernelBudget_of_later_power_of_40430_le (by omega) he hr hr' hc hL hpower hC hM

theorem scaled_boundedSmallCenterKernelBudget_of_later_power {M C m r c z L : ℕ} (hm : 65536 ≤ m) (he : r+z=m)
    (hr : 4≤r) (hr' : r≤54) (hc : 9*c < 4*(r-1)) (hL : L≤2^m)
    (hpower : PowerUpperBound M C) (hC : C≤16) (hM : M≤z+1) :
    (55*L)*(g (2^r)*2^(r^2*z+c*(z+1).choose 2)*g (2^z)) ≤ g (2^m) :=
  scaled_boundedSmallCenterKernelBudget_of_later_power_of_60054_le (by omega) he hr hr' hc hL hpower hC hM

/-- A single prefix comparison on all quotient orders suffices for each bounded kernel
exponent. The factor 55 reserves the entire finite sum over those exponents. -/
theorem scaled_boundedSmallCenterKernelBudget {m r c z L : ℕ} (hm : 65536 ≤ m) (he : r+z=m)
    (hr : 4≤r) (hr' : r≤54) (hc : 9*c < 4*(r-1)) (hL : L≤2^m)
    (hp : FiniteCumulative m) (hpower : PowerUpperBound 56 16) :
    (55*L)*(g (2^r)*2^(r^2*z+c*(z+1).choose 2)*g (2^z)) ≤ g (2^m) := by
  apply scaled_boundedBinaryKernelBudget (by omega) he hr' hL _ hp hpower
  have h := boundedSmallCenter_higman_gap hr hr' hc (show 40430 ≤ r+z by omega)
  rw [he] at h
  linarith only [h]

end Erdos1160

/-- info: 'Erdos1160.scaled_boundedSmallCenterKernelBudget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.scaled_boundedSmallCenterKernelBudget

/-- info: 'Erdos1160.scaled_boundedSmallCenterKernelBudget_of_later_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.scaled_boundedSmallCenterKernelBudget_of_later_power
