module

public import Erdos1160.HigmanCentralThirdLayerThirtyTwoScalarTail
public import Erdos1160.HigmanSmallCentralElementaryScalarTail

import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Tactic.Linarith

/-!
# The bounded third-layer window shares the order-32 effective allocation
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- Below exponent 640 only the order-32 branch contributes. At exponent 640
and above the bounded window contains the order-32 branch. -/
theorem gWith_thirtyTwoOrSmallCentralElementaryScalarAtLeastTwo_le_effective (n : ℕ) (hn : 256 ≤ n) :
    (gWith (fun G => HasCentralElementaryThirdLayerScalarAtLeast 4 2 G ∨
      HasSmallCentralElementaryThirdLayerScalarAtLeastTwo n G) (2 ^ n) : ℝ) ≤
      (2 : ℝ) ^ (higmanExponent (n + 1) - (n : ℝ) - 9) := by
  let P (G : FiniteGrp.{0}) := HasCentralElementaryThirdLayerScalarAtLeast 4 2 G ∨
    HasSmallCentralElementaryThirdLayerScalarAtLeastTwo n G
  by_cases hlarge : 640 ≤ n
  · have hcount : gWith P (2 ^ n) ≤ gWith (HasSmallCentralElementaryThirdLayerScalarAtLeastTwo n) (2 ^ n) :=
      gWith_le_of_order_cover fun _ _ h => by
        rcases h with h | h
        · exact ⟨4, by decide, by omega, h⟩
        · exact h
    calc
      _ ≤ (gWith (HasSmallCentralElementaryThirdLayerScalarAtLeastTwo n) (2 ^ n) : ℝ) := by
        exact_mod_cast hcount
      _ ≤ (2 : ℝ) ^ (higmanExponent (n + 1) - (n : ℝ) - 10) :=
        gWith_smallCentralElementaryThirdLayerScalarAtLeastTwo_le_effective n hlarge
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  · have hcount : gWith P (2 ^ n) ≤ gWith (HasCentralElementaryThirdLayerScalarAtLeast 4 2) (2 ^ n) :=
      gWith_le_of_order_cover fun _ _ h => by
        rcases h with h | ⟨t, ht, htN, _⟩
        · exact h
        · omega
    calc
      _ ≤ (gWith (HasCentralElementaryThirdLayerScalarAtLeast 4 2) (2 ^ n) : ℝ) := by
        exact_mod_cast hcount
      _ ≤ _ := gWith_thirtyTwoScalarRankAtLeastTwo_le_effective n hn

/-- The wider dimension window joins the order-32 family from exponent 640. -/
def HasThirtyTwoOrWideCentralElementaryScalarAtLeastTwo (n : ℕ) (G : FiniteGrp.{0}) : Prop :=
  HasCentralElementaryThirdLayerScalarAtLeast 4 2 G ∨
    (640 ≤ n ∧ HasWideCentralElementaryThirdLayerScalarAtLeastTwo n G)

/-- The wider dimension window shares the order-32 effective allocation
from exponent 640. The order-32 estimate supplies the earlier exponents. -/
theorem gWith_thirtyTwoOrWideCentralElementaryScalarAtLeastTwo_le_effective (n : ℕ) (hn : 256 ≤ n) :
    (gWith (HasThirtyTwoOrWideCentralElementaryScalarAtLeastTwo n) (2 ^ n) : ℝ) ≤
      (2 : ℝ) ^ (higmanExponent (n + 1) - (n : ℝ) - 9) := by
  by_cases hlarge : 640 ≤ n
  · have hcount : gWith (HasThirtyTwoOrWideCentralElementaryScalarAtLeastTwo n) (2 ^ n) ≤
        gWith (HasWideCentralElementaryThirdLayerScalarAtLeastTwo n) (2 ^ n) :=
      gWith_le_of_order_cover fun _ _ h => by
        rcases h with h | ⟨_, h⟩
        · exact ⟨4, by decide, by omega, h⟩
        · exact h
    calc
      _ ≤ (gWith (HasWideCentralElementaryThirdLayerScalarAtLeastTwo n) (2 ^ n) : ℝ) := by
        exact_mod_cast hcount
      _ ≤ (2 : ℝ) ^ (higmanExponent (n + 1) - (n : ℝ) - 10) :=
        gWith_wideCentralElementaryThirdLayerScalarAtLeastTwo_le_effective n hlarge
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  · have hcount : gWith (HasThirtyTwoOrWideCentralElementaryScalarAtLeastTwo n) (2 ^ n) ≤
        gWith (HasCentralElementaryThirdLayerScalarAtLeast 4 2) (2 ^ n) :=
      gWith_le_of_order_cover fun _ _ h => by
        rcases h with h | ⟨h, _⟩
        · exact h
        · exact (hlarge h).elim
    calc
      _ ≤ (gWith (HasCentralElementaryThirdLayerScalarAtLeast 4 2) (2 ^ n) : ℝ) := by
        exact_mod_cast hcount
      _ ≤ _ := gWith_thirtyTwoScalarRankAtLeastTwo_le_effective n hn

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_thirtyTwoOrSmallCentralElementaryScalarAtLeastTwo_le_effective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_thirtyTwoOrSmallCentralElementaryScalarAtLeastTwo_le_effective

/-- info: 'Erdos1160.Higman.gWith_thirtyTwoOrWideCentralElementaryScalarAtLeastTwo_le_effective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_thirtyTwoOrWideCentralElementaryScalarAtLeastTwo_le_effective
