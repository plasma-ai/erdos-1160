module

public import Erdos1160.HigmanNoncentralThirdLayerEffective
public import Erdos1160.Table255ResidualCoverage

/-!
# The row-255 residual after the noncentral order-two third layer
-/

@[expose] public section

namespace Erdos1160

open Higman

/-- The row-255 profiles outside the elementary square and noncentral order-two bounds. -/
def Table255PivotResidual (G : FiniteGrp.{0}) : Prop :=
  Table255Residual G ∧ ¬ HasCentralElementarySquares G ∧ ¬ HasNoncentralSecondLayerAndThirdLayerOrderTwo G

/-- The last table row follows from the residual once the order-two third layer is counted. -/
theorem twoGroupBound_255_of_remaining_pivot_profiles
    (hcount : gWith HasNoncentralSecondLayerAndThirdLayerOrderTwo (2 ^ 255) ≤ 2 ^ 1201876)
    (h : gWith Table255PivotResidual (2 ^ 255) ≤ 2 ^ 1204457 - 2 ^ 1199876 - 2 ^ 1201876) :
    g (2 ^ 255) ^ 4 ≤ 2 ^ twoGroupBound 255 := by
  let P (G : FiniteGrp.{0}) := Table255Residual G ∧ ¬ HasCentralElementarySquares G
  let C (b : Bool) := if b then HasNoncentralSecondLayerAndThirdLayerOrderTwo else Table255PivotResidual
  have hsum := gWith_le_sum_of_order_cover C (n := 2 ^ 255) (P := P) (fun G _ hG => by
    by_cases htwo : HasNoncentralSecondLayerAndThirdLayerOrderTwo G
    · exact ⟨true, htwo⟩
    · exact ⟨false, hG.1, hG.2, htwo⟩)
  rw [Fintype.sum_bool] at hsum
  change gWith P (2 ^ 255) ≤
    gWith HasNoncentralSecondLayerAndThirdLayerOrderTwo (2 ^ 255) + gWith Table255PivotResidual (2 ^ 255) at hsum
  let a : ℕ := 2 ^ 1199876
  let b : ℕ := 2 ^ 1201876
  let c : ℕ := 2 ^ 1204457
  have hsumPowers {i j k : ℕ} (hij : i ≤ j) (hjk : j + 1 ≤ k) : (2 : ℕ) ^ i + 2 ^ j ≤ 2 ^ k := by
    calc
      _ ≤ 2 ^ j + 2 ^ j := Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) hij) _
      _ = 2 ^ (j + 1) := by rw [pow_succ, Nat.mul_two]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) hjk
  have habc := hsumPowers (i := 1199876) (j := 1201876) (k := 1204457) (by decide) (by decide)
  change a + b ≤ c at habc
  have hb : b ≤ c - a := Nat.le_sub_of_add_le' habc
  apply twoGroupBound_255_of_remaining_rank_profiles
  change gWith P (2 ^ 255) ≤ c - a
  change gWith HasNoncentralSecondLayerAndThirdLayerOrderTwo (2 ^ 255) ≤ b at hcount
  change gWith Table255PivotResidual (2 ^ 255) ≤ c - a - b at h
  exact hsum.trans ((Nat.add_le_add hcount h).trans_eq (Nat.add_sub_of_le hb))

end Erdos1160

/-- info: 'Erdos1160.twoGroupBound_255_of_remaining_pivot_profiles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.twoGroupBound_255_of_remaining_pivot_profiles
