module

public import Erdos1160.FiniteDyadicFullActionEightHighRankResidual
public import Erdos1160.FiniteNoncentralEightFullActionRankTwo
public import Erdos1160.Table255RefinedResidual

import Erdos1160.HigmanThirdLayerRankOneUnion

/-!
# Finite dyadic rows after the rank-two order-eight full-action count
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

open Higman

/-- The first-five residual after also counting the rank-two full-action groups. -/
def FiniteDyadicFullActionEightRankTwoResidual (G : FiniteGrp.{0}) : Prop :=
  FiniteDyadicFullActionEightHighRankResidual G ∧ ¬ HasNoncentralThirdLayerOrderEightFullActionRankTwo G

/-- The narrowed first-five residual and all counted families fit the allowance. -/
def FiniteDyadicFullActionEightRankTwoResidualBudget (n : ℕ) : Prop :=
  let u := twoGroupBound n / 4
  gWith FiniteDyadicFullActionEightRankTwoResidual (2 ^ n) +
    (2 ^ (u - 50) + 2 ^ (u - 30) + 2 ^ (u - 19) + 2 ^ (u - 200) + 2 ^ (u - 15) +
      2 ^ (u - 16) + 2 ^ (u - 20) + 2 ^ (u - 5) + 2 ^ (u - 6) + 2 ^ (u - 36) +
      2 ^ (u - 468) + 2 ^ (u - 418) + 2 ^ (u - 162)) ≤ 2 ^ u

/-- The first five original bounds follow from the narrowed residual budget. -/
theorem twoGroupCount_of_finiteDyadicFullActionEightRankTwoResidualBudget {n : ℕ}
    (hn : 47 ≤ n) (hn' : n ≤ 51) (hbudget : FiniteDyadicFullActionEightRankTwoResidualBudget n) :
    g (2 ^ n) ^ 4 ≤ 2 ^ twoGroupBound n := by
  apply twoGroupCount_of_finiteDyadicFullActionEightHighRankResidualBudget hn hn'
  let C (b : Bool) := if b then HasNoncentralThirdLayerOrderEightFullActionRankTwo
    else FiniteDyadicFullActionEightRankTwoResidual
  have hsum := gWith_le_sum_of_order_cover C (n := 2 ^ n) (P := FiniteDyadicFullActionEightHighRankResidual)
    (fun G _ h => by
      by_cases hC : HasNoncentralThirdLayerOrderEightFullActionRankTwo G
      · exact ⟨true, hC⟩
      · exact ⟨false, h, hC⟩)
  rw [Fintype.sum_bool] at hsum
  change gWith FiniteDyadicFullActionEightHighRankResidual (2 ^ n) ≤
    gWith HasNoncentralThirdLayerOrderEightFullActionRankTwo (2 ^ n) +
      gWith FiniteDyadicFullActionEightRankTwoResidual (2 ^ n) at hsum
  have hC := gWith_noncentralThirdLayerOrderEightFullActionRankTwo_le_finite n hn hn'
  unfold FiniteDyadicFullActionEightRankTwoResidualBudget at hbudget
  unfold FiniteDyadicFullActionEightHighRankResidualBudget
  omega

/-- The row-255 residual after also counting the rank-two full-action family. -/
def Table255FullActionEightRankTwoResidual (G : FiniteGrp.{0}) : Prop :=
  Table255RefinedResidual G ∧ ¬ HasNoncentralThirdLayerOrderEightFullActionRankTwo G

/-- The dyadic row at exponent 255 follows from the remaining classes. -/
theorem twoGroupBound_255_of_fullActionEightRankTwo_residual
    (hcount : gWith HasNoncentralSecondLayerAndThirdLayerOrderTwo (2 ^ 255) ≤ 2 ^ 1201876)
    (h : gWith Table255FullActionEightRankTwoResidual (2 ^ 255) ≤
      2 ^ 1204457 - 2 ^ 1199876 - 2 ^ 1201876 - 2 ^ 1193553 - 2 ^ 1195405) :
    g (2 ^ 255) ^ 4 ≤ 2 ^ twoGroupBound 255 := by
  let C (b : Bool) := if b then HasNoncentralThirdLayerOrderEightFullActionRankTwo
    else Table255FullActionEightRankTwoResidual
  have hsum := gWith_le_sum_of_order_cover C (n := 2 ^ 255) (P := Table255RefinedResidual)
    (fun G _ h => by
      by_cases hC : HasNoncentralThirdLayerOrderEightFullActionRankTwo G
      · exact ⟨true, hC⟩
      · exact ⟨false, h, hC⟩)
  rw [Fintype.sum_bool] at hsum
  change gWith Table255RefinedResidual (2 ^ 255) ≤
    gWith HasNoncentralThirdLayerOrderEightFullActionRankTwo (2 ^ 255) +
      gWith Table255FullActionEightRankTwoResidual (2 ^ 255) at hsum
  let a : ℕ := 2 ^ 1199876
  let b : ℕ := 2 ^ 1201876
  let c : ℕ := 2 ^ 1204457
  let p : ℕ := 2 ^ 1193553
  let q : ℕ := 2 ^ 1195405
  have hsumPowers {i j k l m : ℕ} (hij : i ≤ j) (hkj : k ≤ j) (hlj : l ≤ j) (hjm : j + 2 ≤ m) :
      (2 : ℕ) ^ i + (2 ^ j + (2 ^ k + 2 ^ l)) ≤ 2 ^ m := by
    calc
      _ ≤ 2 ^ j + (2 ^ j + (2 ^ j + 2 ^ j)) := Nat.add_le_add
        (Nat.pow_le_pow_right (by decide) hij) (Nat.add_le_add_left
          (Nat.add_le_add (Nat.pow_le_pow_right (by decide) hkj) (Nat.pow_le_pow_right (by decide) hlj)) _)
      _ ≤ 2 ^ (j + 2) := by rw [pow_add]; omega
      _ ≤ _ := Nat.pow_le_pow_right (by decide) hjm
  have hcap := hsumPowers (i := 1199876) (j := 1201876) (k := 1193553) (l := 1195405) (m := 1204457)
    (by decide) (by decide) (by decide) (by decide)
  change a + (b + (p + q)) ≤ c at hcap
  have hq : q ≤ c - a - b - p := Nat.le_sub_of_add_le' (Nat.le_sub_of_add_le' (Nat.le_sub_of_add_le' hcap))
  apply twoGroupBound_255_of_refined_residual hcount
  change gWith Table255RefinedResidual (2 ^ 255) ≤ c - a - b - p
  change gWith Table255FullActionEightRankTwoResidual (2 ^ 255) ≤ c - a - b - p - q at h
  exact hsum.trans ((Nat.add_le_add gWith_noncentralThirdLayerOrderEightFullActionRankTwo_le_row255 h).trans_eq
    (Nat.add_sub_of_le hq))

end Erdos1160

/-- info: 'Erdos1160.twoGroupCount_of_finiteDyadicFullActionEightRankTwoResidualBudget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.twoGroupCount_of_finiteDyadicFullActionEightRankTwoResidualBudget

/-- info: 'Erdos1160.twoGroupBound_255_of_fullActionEightRankTwo_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.twoGroupBound_255_of_fullActionEightRankTwo_residual
