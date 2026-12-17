module

public import Erdos1160.Table255CentralThirdLayerLarge

/-!
# The row-255 residual after the central large-third-layer count
-/

@[expose] public section

namespace Erdos1160

open Higman

/-- The row-255 groups after removing the elementary square, noncentral order-two,
and central third-layer-order-at-least-eight contributions. -/
def Table255RefinedResidual (G : FiniteGrp.{0}) : Prop :=
  Table255PivotResidual G ∧ ¬ Table255CentralThirdLayerLarge G

/-- The row-255 bound with the central large-third-layer contribution removed. -/
theorem twoGroupBound_255_of_refined_residual
    (hcount : gWith HasNoncentralSecondLayerAndThirdLayerOrderTwo (2 ^ 255) ≤ 2 ^ 1201876)
    (h : gWith Table255RefinedResidual (2 ^ 255) ≤
      2 ^ 1204457 - 2 ^ 1199876 - 2 ^ 1201876 - 2 ^ 1193553) :
    g (2 ^ 255) ^ 4 ≤ 2 ^ twoGroupBound 255 := by
  let C (b : Bool) := if b then Table255CentralThirdLayerLarge else Table255RefinedResidual
  have hsum := gWith_le_sum_of_order_cover C (n := 2 ^ 255) (P := Table255PivotResidual) (fun G _ hG => by
    by_cases hlarge : Table255CentralThirdLayerLarge G
    · exact ⟨true, hlarge⟩
    · exact ⟨false, hG, hlarge⟩)
  rw [Fintype.sum_bool] at hsum
  change gWith Table255PivotResidual (2 ^ 255) ≤
    gWith Table255CentralThirdLayerLarge (2 ^ 255) + gWith Table255RefinedResidual (2 ^ 255) at hsum
  let a : ℕ := 2 ^ 1199876
  let b : ℕ := 2 ^ 1201876
  let c : ℕ := 2 ^ 1204457
  let p : ℕ := 2 ^ 1193553
  have hsumPowers {i j k l : ℕ} (hij : i ≤ j) (hkj : k ≤ j) (hjl : j + 2 ≤ l) :
      (2 : ℕ) ^ i + (2 ^ j + 2 ^ k) ≤ 2 ^ l := by
    calc
      _ ≤ 2 ^ j + (2 ^ j + 2 ^ j) := Nat.add_le_add
        (Nat.pow_le_pow_right (by decide) hij) (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) hkj) _)
      _ ≤ 2 ^ (j + 2) := by rw [pow_add]; omega
      _ ≤ _ := Nat.pow_le_pow_right (by decide) hjl
  have hcap := hsumPowers (i := 1199876) (j := 1201876) (k := 1193553) (l := 1204457)
    (by decide) (by decide) (by decide)
  change a + (b + p) ≤ c at hcap
  have hp : p ≤ c - a - b := Nat.le_sub_of_add_le' (Nat.le_sub_of_add_le' hcap)
  apply twoGroupBound_255_of_remaining_pivot_profiles hcount
  change gWith Table255PivotResidual (2 ^ 255) ≤ c - a - b
  change gWith Table255RefinedResidual (2 ^ 255) ≤ c - a - b - p at h
  exact hsum.trans ((Nat.add_le_add centralThirdLayerLarge_count_255_le h).trans_eq (Nat.add_sub_of_le hp))

end Erdos1160

/-- info: 'Erdos1160.twoGroupBound_255_of_refined_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.twoGroupBound_255_of_refined_residual
