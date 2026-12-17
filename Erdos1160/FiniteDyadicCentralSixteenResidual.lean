module

public import Erdos1160.FiniteDyadicHighScalarSixteenResidual
public import Erdos1160.HigmanCentralThirdLayerSixteenExteriorBounds

import Erdos1160.HigmanThirdLayerRankOneUnion

/-!
# Finite dyadic rows after the two central order-sixteen counts
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

open Higman

/-- The spanning rank-two family can be removed from any class predicate in the finite range. -/
theorem gWith_le_after_excluding_sixteenRankTwoSpanning (P : FiniteGrp.{0} → Prop) {n : ℕ}
    (hlo : 47 ≤ n) (hhi : n ≤ 255) :
    gWith P (2 ^ n) ≤ gWith (fun G => P G ∧ ¬ HasCentralThirdLayerSixteenRankTwoSpanning G) (2 ^ n) +
      2 ^ (twoGroupBound n / 4 - 147) := by
  let Q (b : Bool) : FiniteGrp.{0} → Prop := if b then fun G => P G ∧ ¬ HasCentralThirdLayerSixteenRankTwoSpanning G
    else HasCentralThirdLayerSixteenRankTwoSpanning
  have hsum := gWith_le_sum_of_order_cover Q (n := 2 ^ n) (P := P) (fun G _ hG => by
    by_cases h : HasCentralThirdLayerSixteenRankTwoSpanning G
    · exact ⟨false, h⟩
    · exact ⟨true, hG, h⟩)
  rw [Fintype.sum_bool] at hsum
  change gWith P (2 ^ n) ≤ gWith (fun G => P G ∧ ¬ HasCentralThirdLayerSixteenRankTwoSpanning G) (2 ^ n) +
    gWith HasCentralThirdLayerSixteenRankTwoSpanning (2 ^ n) at hsum
  exact hsum.trans (Nat.add_le_add_left (gWith_sixteenRankTwoSpanning_le_finite hlo hhi) _)

/-- A table row follows from a budget excluding both counted order-sixteen families. -/
theorem twoGroupCount_of_centralSixteen_residual {n : ℕ} (hlo : 47 ≤ n) (hhi : n ≤ 255)
    (h : gWith (fun G => ¬ HasCentralThirdLayerSixteenHighScalar G ∧
        ¬ HasCentralThirdLayerSixteenRankTwoSpanning G) (2 ^ n) +
      (2 ^ (twoGroupBound n / 4 - 49) + 2 ^ (twoGroupBound n / 4 - 147)) ≤ 2 ^ (twoGroupBound n / 4)) :
    g (2 ^ n) ^ 4 ≤ 2 ^ twoGroupBound n := by
  apply twoGroupCount_of_highScalarSixteen_residual hlo hhi
  have hsum := gWith_le_after_excluding_sixteenRankTwoSpanning (fun G => ¬ HasCentralThirdLayerSixteenHighScalar G)
    hlo hhi
  omega

/-- The first-five residual after also counting the spanning rank-two family. -/
def FiniteDyadicCentralSixteenResidual (G : FiniteGrp.{0}) : Prop :=
  FiniteDyadicHighScalarSixteenResidual G ∧ ¬ HasCentralThirdLayerSixteenRankTwoSpanning G

/-- The narrowed first-five residual and all counted families fit the allowance. -/
def FiniteDyadicCentralSixteenResidualBudget (n : ℕ) : Prop :=
  let u := twoGroupBound n / 4
  gWith FiniteDyadicCentralSixteenResidual (2 ^ n) +
    (2 ^ (u - 50) + 2 ^ (u - 30) + 2 ^ (u - 19) + 2 ^ (u - 200) + 2 ^ (u - 15) +
      2 ^ (u - 16) + 2 ^ (u - 20) + 2 ^ (u - 5) + 2 ^ (u - 6) + 2 ^ (u - 36) +
      2 ^ (u - 468) + 2 ^ (u - 418) + 2 ^ (u - 162) + 2 ^ (u - 49) + 2 ^ (u - 147)) ≤ 2 ^ u

/-- The first five table entries follow from the narrowed residual budget. -/
theorem twoGroupCount_of_finiteDyadicCentralSixteenResidualBudget {n : ℕ}
    (hn : 47 ≤ n) (hn' : n ≤ 51) (hbudget : FiniteDyadicCentralSixteenResidualBudget n) :
    g (2 ^ n) ^ 4 ≤ 2 ^ twoGroupBound n := by
  apply twoGroupCount_of_finiteDyadicHighScalarSixteenResidualBudget hn hn'
  have hsum := gWith_le_after_excluding_sixteenRankTwoSpanning FiniteDyadicHighScalarSixteenResidual hn
    (hn'.trans (by decide : 51 ≤ 255))
  change gWith FiniteDyadicHighScalarSixteenResidual (2 ^ n) ≤
    gWith FiniteDyadicCentralSixteenResidual (2 ^ n) + 2 ^ (twoGroupBound n / 4 - 147) at hsum
  unfold FiniteDyadicCentralSixteenResidualBudget at hbudget
  unfold FiniteDyadicHighScalarSixteenResidualBudget
  omega

/-- The row-255 residual after also counting the spanning rank-two family. -/
def Table255CentralSixteenResidual (G : FiniteGrp.{0}) : Prop :=
  Table255HighScalarSixteenResidual G ∧ ¬ HasCentralThirdLayerSixteenRankTwoSpanning G

private theorem six_binary_powers_le {a b c d e f g : ℕ}
    (ha : a ≤ e) (hb : b ≤ e) (hc : c ≤ e) (hd : d ≤ e) (hf : f ≤ e) (hg : e + 3 ≤ g) :
    (2 : ℕ) ^ a + (2 ^ b + (2 ^ c + (2 ^ d + (2 ^ e + 2 ^ f)))) ≤ 2 ^ g := by
  have he {i : ℕ} (hi : i ≤ e) : (2 : ℕ) ^ i ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) hi
  calc
    _ ≤ 2 ^ e + (2 ^ e + (2 ^ e + (2 ^ e + (2 ^ e + 2 ^ e)))) := Nat.add_le_add (he ha)
      (Nat.add_le_add (he hb) (Nat.add_le_add (he hc) (Nat.add_le_add (he hd) (Nat.add_le_add_left (he hf) _))))
    _ ≤ 2 ^ (e + 3) := by rw [pow_add]; omega
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hg

/-- The row at exponent 255 follows from the narrowed count of residual classes. -/
theorem twoGroupBound_255_of_centralSixteen_residual
    (hcount : gWith HasNoncentralSecondLayerAndThirdLayerOrderTwo (2 ^ 255) ≤ 2 ^ 1201876)
    (h : gWith Table255CentralSixteenResidual (2 ^ 255) ≤
      2 ^ 1204457 - 2 ^ 1199876 - 2 ^ 1201876 - 2 ^ 1193553 - 2 ^ 1195405 - 2 ^ 1204409 - 2 ^ 1204311) :
    g (2 ^ 255) ^ 4 ≤ 2 ^ twoGroupBound 255 := by
  have hsum := gWith_le_after_excluding_sixteenRankTwoSpanning Table255HighScalarSixteenResidual
    (by decide : 47 ≤ 255) (by decide : 255 ≤ 255)
  rw [show twoGroupBound 255 / 4 - 147 = 1204311 by decide +kernel] at hsum
  change gWith Table255HighScalarSixteenResidual (2 ^ 255) ≤
    gWith Table255CentralSixteenResidual (2 ^ 255) + 2 ^ 1204311 at hsum
  have hcap := six_binary_powers_le (a := 1199876) (b := 1201876) (c := 1193553) (d := 1195405)
    (e := 1204409) (f := 1204311) (g := 1204457) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hz : 2 ^ 1204311 ≤ 2 ^ 1204457 - 2 ^ 1199876 - 2 ^ 1201876 - 2 ^ 1193553 - 2 ^ 1195405 - 2 ^ 1204409 :=
    Nat.le_sub_of_add_le' (Nat.le_sub_of_add_le' (Nat.le_sub_of_add_le'
      (Nat.le_sub_of_add_le' (Nat.le_sub_of_add_le' hcap))))
  apply twoGroupBound_255_of_highScalarSixteen_residual hcount
  exact hsum.trans ((Nat.add_le_add_right h _).trans_eq (Nat.sub_add_cancel hz))

/-- Assemble the finite table using the narrowed endpoint residuals and the middle-row bounds. -/
theorem twoGroupCountsBelow_256_of_centralSixteen_endpoint_residuals
    (hfirst : ∀ n, 47 ≤ n → n ≤ 51 → FiniteDyadicCentralSixteenResidualBudget n)
    (hmiddle : ∀ n, 52 ≤ n → n ≤ 254 → g (2 ^ n) ^ 4 ≤ 2 ^ twoGroupBound n)
    (hlast : gWith Table255CentralSixteenResidual (2 ^ 255) ≤
      2 ^ 1204457 - 2 ^ 1199876 - 2 ^ 1201876 - 2 ^ 1193553 - 2 ^ 1195405 - 2 ^ 1204409 - 2 ^ 1204311) :
    TwoGroupCountsBelow 256 := by
  intro n hn _ hn'
  by_cases hearly : n ≤ 51
  · exact twoGroupCount_of_finiteDyadicCentralSixteenResidualBudget hn hearly (hfirst n hn hearly)
  by_cases hlastRow : n = 255
  · subst n
    exact twoGroupBound_255_of_centralSixteen_residual noncentralSecondLayerAndThirdLayerOrderTwo_count_row255_le hlast
  · exact hmiddle n (by omega) (by omega)

/-- Assemble all 209 finite rows with both order-sixteen families removed from the residuals. -/
theorem twoGroupCountsBelow_256_of_centralSixteen_residual_rows
    (hfirst : ∀ n, 47 ≤ n → n ≤ 51 → FiniteDyadicCentralSixteenResidualBudget n)
    (hmiddle : ∀ n, 52 ≤ n → n ≤ 254 →
      gWith (fun G => ¬ HasCentralThirdLayerSixteenHighScalar G ∧ ¬ HasCentralThirdLayerSixteenRankTwoSpanning G) (2 ^ n) +
        (2 ^ (twoGroupBound n / 4 - 49) + 2 ^ (twoGroupBound n / 4 - 147)) ≤ 2 ^ (twoGroupBound n / 4))
    (hlast : gWith Table255CentralSixteenResidual (2 ^ 255) ≤
      2 ^ 1204457 - 2 ^ 1199876 - 2 ^ 1201876 - 2 ^ 1193553 - 2 ^ 1195405 - 2 ^ 1204409 - 2 ^ 1204311) :
    TwoGroupCountsBelow 256 :=
  twoGroupCountsBelow_256_of_centralSixteen_endpoint_residuals hfirst
    (fun n hn hn' => twoGroupCount_of_centralSixteen_residual (by omega) (by omega) (hmiddle n hn hn')) hlast

end Erdos1160

/-- info: 'Erdos1160.twoGroupCountsBelow_256_of_centralSixteen_residual_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.twoGroupCountsBelow_256_of_centralSixteen_residual_rows

/-- info: 'Erdos1160.twoGroupCount_of_finiteDyadicCentralSixteenResidualBudget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.twoGroupCount_of_finiteDyadicCentralSixteenResidualBudget

/-- info: 'Erdos1160.twoGroupBound_255_of_centralSixteen_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.twoGroupBound_255_of_centralSixteen_residual
