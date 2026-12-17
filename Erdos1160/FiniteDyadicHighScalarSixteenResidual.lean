module

public import Erdos1160.DyadicPowers
public import Erdos1160.FiniteDyadicFullActionEightRankTwoResidual
public import Erdos1160.HigmanCentralThirdLayerSixteenFinite
public import Erdos1160.Row255ThirdLayerPivotCount

import Erdos1160.HigmanThirdLayerRankOneUnion

/-!
# Finite dyadic rows after the high-scalar central order-sixteen count
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

open Higman

/-- The high-scalar family can be removed from any class predicate in the finite range. -/
theorem gWith_le_after_excluding_highScalarSixteenThirdLayer (P : FiniteGrp.{0} → Prop) {n : ℕ}
    (hlo : 47 ≤ n) (hhi : n ≤ 255) :
    gWith P (2 ^ n) ≤ gWith (fun G => P G ∧ ¬ HasCentralThirdLayerSixteenHighScalar G) (2 ^ n) +
      2 ^ (twoGroupBound n / 4 - 49) := by
  let Q (b : Bool) : FiniteGrp.{0} → Prop := if b then fun G => P G ∧ ¬ HasCentralThirdLayerSixteenHighScalar G
    else HasCentralThirdLayerSixteenHighScalar
  have hsum := gWith_le_sum_of_order_cover Q (n := 2 ^ n) (P := P) (fun G _ hG => by
    by_cases h : HasCentralThirdLayerSixteenHighScalar G
    · exact ⟨false, h⟩
    · exact ⟨true, hG, h⟩)
  rw [Fintype.sum_bool] at hsum
  change gWith P (2 ^ n) ≤ gWith (fun G => P G ∧ ¬ HasCentralThirdLayerSixteenHighScalar G) (2 ^ n) +
    gWith HasCentralThirdLayerSixteenHighScalar (2 ^ n) at hsum
  exact hsum.trans (Nat.add_le_add_left (gWith_highScalarSixteenThirdLayer_le_finite hlo hhi) _)

/-- A table row follows from a budget excluding the high-scalar order-sixteen family. -/
theorem twoGroupCount_of_highScalarSixteen_residual {n : ℕ} (hlo : 47 ≤ n) (hhi : n ≤ 255)
    (h : gWith (fun G => ¬ HasCentralThirdLayerSixteenHighScalar G) (2 ^ n) + 2 ^ (twoGroupBound n / 4 - 49) ≤
      2 ^ (twoGroupBound n / 4)) : g (2 ^ n) ^ 4 ≤ 2 ^ twoGroupBound n := by
  have hsum := gWith_le_after_excluding_highScalarSixteenThirdLayer (fun _ => True) hlo hhi
  rw [show gWith (fun _ => True) (2 ^ n) = g (2 ^ n) by simp [gWith, g]] at hsum
  simp only [true_and] at hsum
  calc
    _ ≤ (2 ^ (twoGroupBound n / 4)) ^ 4 := Nat.pow_le_pow_left (hsum.trans h) _
    _ = 2 ^ (twoGroupBound n / 4 * 4) := (pow_mul _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _)

/-- The first-five residual after also counting the high-scalar order-sixteen family. -/
def FiniteDyadicHighScalarSixteenResidual (G : FiniteGrp.{0}) : Prop :=
  FiniteDyadicFullActionEightRankTwoResidual G ∧ ¬ HasCentralThirdLayerSixteenHighScalar G

/-- The narrowed first-five residual and all counted families fit the allowance. -/
def FiniteDyadicHighScalarSixteenResidualBudget (n : ℕ) : Prop :=
  let u := twoGroupBound n / 4
  gWith FiniteDyadicHighScalarSixteenResidual (2 ^ n) +
    (2 ^ (u - 50) + 2 ^ (u - 30) + 2 ^ (u - 19) + 2 ^ (u - 200) + 2 ^ (u - 15) +
      2 ^ (u - 16) + 2 ^ (u - 20) + 2 ^ (u - 5) + 2 ^ (u - 6) + 2 ^ (u - 36) +
      2 ^ (u - 468) + 2 ^ (u - 418) + 2 ^ (u - 162) + 2 ^ (u - 49)) ≤ 2 ^ u

/-- The first five table entries follow from the narrowed residual budget. -/
theorem twoGroupCount_of_finiteDyadicHighScalarSixteenResidualBudget {n : ℕ}
    (hn : 47 ≤ n) (hn' : n ≤ 51) (hbudget : FiniteDyadicHighScalarSixteenResidualBudget n) :
    g (2 ^ n) ^ 4 ≤ 2 ^ twoGroupBound n := by
  apply twoGroupCount_of_finiteDyadicFullActionEightRankTwoResidualBudget hn hn'
  have hsum := gWith_le_after_excluding_highScalarSixteenThirdLayer FiniteDyadicFullActionEightRankTwoResidual hn
    (hn'.trans (by decide : 51 ≤ 255))
  change gWith FiniteDyadicFullActionEightRankTwoResidual (2 ^ n) ≤
    gWith FiniteDyadicHighScalarSixteenResidual (2 ^ n) + 2 ^ (twoGroupBound n / 4 - 49) at hsum
  unfold FiniteDyadicHighScalarSixteenResidualBudget at hbudget
  unfold FiniteDyadicFullActionEightRankTwoResidualBudget
  omega

/-- The row-255 residual after also counting the high-scalar order-sixteen family. -/
def Table255HighScalarSixteenResidual (G : FiniteGrp.{0}) : Prop :=
  Table255FullActionEightRankTwoResidual G ∧ ¬ HasCentralThirdLayerSixteenHighScalar G

private theorem five_binary_powers_le {a b c d e f : ℕ} (ha : a ≤ e) (hb : b ≤ e) (hc : c ≤ e) (hd : d ≤ e)
    (hf : e + 3 ≤ f) : (2 : ℕ) ^ a + (2 ^ b + (2 ^ c + (2 ^ d + 2 ^ e))) ≤ 2 ^ f := by
  have he {i : ℕ} (hi : i ≤ e) : (2 : ℕ) ^ i ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) hi
  calc
    _ ≤ 2 ^ e + (2 ^ e + (2 ^ e + (2 ^ e + 2 ^ e))) := Nat.add_le_add (he ha)
      (Nat.add_le_add (he hb) (Nat.add_le_add (he hc) (Nat.add_le_add_right (he hd) _)))
    _ ≤ 2 ^ (e + 3) := by rw [pow_add]; omega
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hf

/-- The row at exponent 255 follows from the narrowed count of residual classes. -/
theorem twoGroupBound_255_of_highScalarSixteen_residual
    (hcount : gWith HasNoncentralSecondLayerAndThirdLayerOrderTwo (2 ^ 255) ≤ 2 ^ 1201876)
    (h : gWith Table255HighScalarSixteenResidual (2 ^ 255) ≤
      2 ^ 1204457 - 2 ^ 1199876 - 2 ^ 1201876 - 2 ^ 1193553 - 2 ^ 1195405 - 2 ^ 1204409) :
    g (2 ^ 255) ^ 4 ≤ 2 ^ twoGroupBound 255 := by
  have hsum := gWith_le_after_excluding_highScalarSixteenThirdLayer Table255FullActionEightRankTwoResidual
    (by decide : 47 ≤ 255) (by decide : 255 ≤ 255)
  rw [show twoGroupBound 255 / 4 - 49 = 1204409 by decide +kernel] at hsum
  change gWith Table255FullActionEightRankTwoResidual (2 ^ 255) ≤
    gWith Table255HighScalarSixteenResidual (2 ^ 255) + 2 ^ 1204409 at hsum
  have hcap := five_binary_powers_le (a := 1199876) (b := 1201876) (c := 1193553)
    (d := 1195405) (e := 1204409) (f := 1204457) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hz : 2 ^ 1204409 ≤ 2 ^ 1204457 - 2 ^ 1199876 - 2 ^ 1201876 - 2 ^ 1193553 - 2 ^ 1195405 :=
    Nat.le_sub_of_add_le' (Nat.le_sub_of_add_le' (Nat.le_sub_of_add_le' (Nat.le_sub_of_add_le' hcap)))
  apply twoGroupBound_255_of_fullActionEightRankTwo_residual hcount
  exact hsum.trans ((Nat.add_le_add_right h _).trans_eq (Nat.sub_add_cancel hz))

/-- Assemble the finite table using the narrowed endpoint residuals and the middle-row bounds. -/
theorem twoGroupCountsBelow_256_of_highScalarSixteen_endpoint_residuals
    (hfirst : ∀ n, 47 ≤ n → n ≤ 51 → FiniteDyadicHighScalarSixteenResidualBudget n)
    (hmiddle : ∀ n, 52 ≤ n → n ≤ 254 → g (2 ^ n) ^ 4 ≤ 2 ^ twoGroupBound n)
    (hlast : gWith Table255HighScalarSixteenResidual (2 ^ 255) ≤
      2 ^ 1204457 - 2 ^ 1199876 - 2 ^ 1201876 - 2 ^ 1193553 - 2 ^ 1195405 - 2 ^ 1204409) :
    TwoGroupCountsBelow 256 := by
  intro n hn _ hn'
  by_cases hearly : n ≤ 51
  · exact twoGroupCount_of_finiteDyadicHighScalarSixteenResidualBudget hn hearly (hfirst n hn hearly)
  by_cases hlastRow : n = 255
  · subst n
    exact twoGroupBound_255_of_highScalarSixteen_residual noncentralSecondLayerAndThirdLayerOrderTwo_count_row255_le hlast
  · exact hmiddle n (by omega) (by omega)

/-- Assemble all 209 finite rows with the high-scalar family removed from each residual. -/
theorem twoGroupCountsBelow_256_of_highScalarSixteen_residual_rows
    (hfirst : ∀ n, 47 ≤ n → n ≤ 51 → FiniteDyadicHighScalarSixteenResidualBudget n)
    (hmiddle : ∀ n, 52 ≤ n → n ≤ 254 →
      gWith (fun G => ¬ HasCentralThirdLayerSixteenHighScalar G) (2 ^ n) + 2 ^ (twoGroupBound n / 4 - 49) ≤
        2 ^ (twoGroupBound n / 4))
    (hlast : gWith Table255HighScalarSixteenResidual (2 ^ 255) ≤
      2 ^ 1204457 - 2 ^ 1199876 - 2 ^ 1201876 - 2 ^ 1193553 - 2 ^ 1195405 - 2 ^ 1204409) :
    TwoGroupCountsBelow 256 :=
  twoGroupCountsBelow_256_of_highScalarSixteen_endpoint_residuals hfirst
    (fun n hn hn' => twoGroupCount_of_highScalarSixteen_residual (by omega) (by omega) (hmiddle n hn hn')) hlast

end Erdos1160

/-- info: 'Erdos1160.twoGroupCountsBelow_256_of_highScalarSixteen_residual_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.twoGroupCountsBelow_256_of_highScalarSixteen_residual_rows

/-- info: 'Erdos1160.twoGroupCount_of_finiteDyadicHighScalarSixteenResidualBudget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.twoGroupCount_of_finiteDyadicHighScalarSixteenResidualBudget

/-- info: 'Erdos1160.twoGroupBound_255_of_highScalarSixteen_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.twoGroupBound_255_of_highScalarSixteen_residual
