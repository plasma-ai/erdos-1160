module

public import Erdos1160.FiniteDyadicCentralElementarySixteenResidual
public import Erdos1160.HigmanCentralThirdLayerThirtyTwoCappedFinite

import Erdos1160.HigmanThirdLayerRankOneUnion

/-!
# Finite dyadic rows after the high-scalar central order-thirty-two count
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

open Higman

/-- The central elementary order-thirty-two family with scalar rank at least five
can be removed from any class predicate in the finite range. -/
theorem gWith_le_after_excluding_highScalarThirtyTwoThirdLayer (P : FiniteGrp.{0} → Prop) {n : ℕ}
    (hlo : 47 ≤ n) (hhi : n ≤ 255) :
    gWith P (2 ^ n) ≤ gWith (fun G => P G ∧ ¬ HasCentralElementaryThirdLayerScalarAtLeast 4 5 G) (2 ^ n) +
      2 ^ (twoGroupBound n / 4 - 81) := by
  let Q (b : Bool) : FiniteGrp.{0} → Prop :=
    if b then fun G => P G ∧ ¬ HasCentralElementaryThirdLayerScalarAtLeast 4 5 G
    else HasCentralElementaryThirdLayerScalarAtLeast 4 5
  have hsum := gWith_le_sum_of_order_cover Q (n := 2 ^ n) (P := P) (fun G _ hG => by
    by_cases h : HasCentralElementaryThirdLayerScalarAtLeast 4 5 G
    · exact ⟨false, h⟩
    · exact ⟨true, hG, h⟩)
  rw [Fintype.sum_bool] at hsum
  change gWith P (2 ^ n) ≤
    gWith (fun G => P G ∧ ¬ HasCentralElementaryThirdLayerScalarAtLeast 4 5 G) (2 ^ n) +
      gWith (HasCentralElementaryThirdLayerScalarAtLeast 4 5) (2 ^ n) at hsum
  exact hsum.trans (Nat.add_le_add_left (gWith_thirtyTwoScalarRankAtLeastFive_le_finite hlo hhi) _)

/-- A table row follows from a budget excluding the counted order-sixteen and
order-thirty-two families. -/
theorem twoGroupCount_of_centralElementarySixteen_and_highScalarThirtyTwo_residual {n : ℕ}
    (hlo : 47 ≤ n) (hhi : n ≤ 255)
    (h : gWith (fun G => ¬ HasNoncentralSecondLayerAndCentralElementaryThirdLayerOrderSixteen G ∧
        ¬ HasCentralElementaryThirdLayerScalarAtLeast 4 5 G) (2 ^ n) +
      (2 ^ (twoGroupBound n / 4 - 47) + 2 ^ (twoGroupBound n / 4 - 81)) ≤
      2 ^ (twoGroupBound n / 4)) : g (2 ^ n) ^ 4 ≤ 2 ^ twoGroupBound n := by
  apply twoGroupCount_of_centralElementarySixteen_residual hlo hhi
  have hsum := gWith_le_after_excluding_highScalarThirtyTwoThirdLayer
    (fun G => ¬ HasNoncentralSecondLayerAndCentralElementaryThirdLayerOrderSixteen G) hlo hhi
  omega

/-- The first-five residual after also counting the high-scalar order-thirty-two family. -/
def FiniteDyadicHighScalarThirtyTwoResidual (G : FiniteGrp.{0}) : Prop :=
  FiniteDyadicCentralElementarySixteenResidual G ∧ ¬ HasCentralElementaryThirdLayerScalarAtLeast 4 5 G

/-- The narrowed first-five residual and all counted families fit the allowance. -/
def FiniteDyadicHighScalarThirtyTwoResidualBudget (n : ℕ) : Prop :=
  let u := twoGroupBound n / 4
  gWith FiniteDyadicHighScalarThirtyTwoResidual (2 ^ n) +
    (2 ^ (u - 50) + 2 ^ (u - 30) + 2 ^ (u - 19) + 2 ^ (u - 200) + 2 ^ (u - 15) +
      2 ^ (u - 16) + 2 ^ (u - 20) + 2 ^ (u - 5) + 2 ^ (u - 6) + 2 ^ (u - 36) +
      2 ^ (u - 468) + 2 ^ (u - 418) + 2 ^ (u - 162) + 2 ^ (u - 47) + 2 ^ (u - 81)) ≤ 2 ^ u

/-- The first five table entries follow from the narrowed residual budget. -/
theorem twoGroupCount_of_finiteDyadicHighScalarThirtyTwoResidualBudget {n : ℕ}
    (hn : 47 ≤ n) (hn' : n ≤ 51) (hbudget : FiniteDyadicHighScalarThirtyTwoResidualBudget n) :
    g (2 ^ n) ^ 4 ≤ 2 ^ twoGroupBound n := by
  apply twoGroupCount_of_finiteDyadicCentralElementarySixteenResidualBudget hn hn'
  have hsum := gWith_le_after_excluding_highScalarThirtyTwoThirdLayer FiniteDyadicCentralElementarySixteenResidual hn
    (hn'.trans (by decide : 51 ≤ 255))
  change gWith FiniteDyadicCentralElementarySixteenResidual (2 ^ n) ≤
    gWith FiniteDyadicHighScalarThirtyTwoResidual (2 ^ n) + 2 ^ (twoGroupBound n / 4 - 81) at hsum
  unfold FiniteDyadicHighScalarThirtyTwoResidualBudget at hbudget
  unfold FiniteDyadicCentralElementarySixteenResidualBudget
  omega

/-- The row-255 residual after also counting the high-scalar order-thirty-two family. -/
def Table255HighScalarThirtyTwoResidual (G : FiniteGrp.{0}) : Prop :=
  Table255CentralElementarySixteenResidual G ∧ ¬ HasCentralElementaryThirdLayerScalarAtLeast 4 5 G

private theorem six_binary_powers_le {a b c d e f cap : ℕ} (ha : a ≤ e) (hb : b ≤ e) (hc : c ≤ e)
    (hd : d ≤ e) (hf : f ≤ e) (hcap : e + 3 ≤ cap) :
    (2 : ℕ) ^ a + (2 ^ b + (2 ^ c + (2 ^ d + (2 ^ e + 2 ^ f)))) ≤ 2 ^ cap := by
  have he {i : ℕ} (hi : i ≤ e) : (2 : ℕ) ^ i ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) hi
  calc
    _ ≤ 2 ^ e * 8 := by
      have h₁ := he ha
      have h₂ := he hb
      have h₃ := he hc
      have h₄ := he hd
      have h₅ := he hf
      omega
    _ = 2 ^ (e + 3) := (pow_add (2 : ℕ) e 3).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hcap

/-- The row at exponent 255 follows from the narrowed count of residual classes. -/
theorem twoGroupBound_255_of_highScalarThirtyTwo_residual
    (hcount : gWith HasNoncentralSecondLayerAndThirdLayerOrderTwo (2 ^ 255) ≤ 2 ^ 1201876)
    (h : gWith Table255HighScalarThirtyTwoResidual (2 ^ 255) ≤
      2 ^ 1204457 - 2 ^ 1199876 - 2 ^ 1201876 - 2 ^ 1193553 - 2 ^ 1195405 - 2 ^ 1204411 -
        2 ^ 1204377) : g (2 ^ 255) ^ 4 ≤ 2 ^ twoGroupBound 255 := by
  have hsum := gWith_le_after_excluding_highScalarThirtyTwoThirdLayer Table255CentralElementarySixteenResidual
    (by decide : 47 ≤ 255) (by decide : 255 ≤ 255)
  rw [show twoGroupBound 255 / 4 - 81 = 1204377 by decide +kernel] at hsum
  change gWith Table255CentralElementarySixteenResidual (2 ^ 255) ≤
    gWith Table255HighScalarThirtyTwoResidual (2 ^ 255) + 2 ^ 1204377 at hsum
  have hcap := six_binary_powers_le (a := 1199876) (b := 1201876) (c := 1193553)
    (d := 1195405) (e := 1204411) (f := 1204377) (cap := 1204457)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hz : 2 ^ 1204377 ≤
      2 ^ 1204457 - 2 ^ 1199876 - 2 ^ 1201876 - 2 ^ 1193553 - 2 ^ 1195405 - 2 ^ 1204411 :=
    Nat.le_sub_of_add_le' (Nat.le_sub_of_add_le' (Nat.le_sub_of_add_le'
      (Nat.le_sub_of_add_le' (Nat.le_sub_of_add_le' hcap))))
  apply twoGroupBound_255_of_centralElementarySixteen_residual hcount
  exact hsum.trans ((Nat.add_le_add_right h _).trans_eq (Nat.sub_add_cancel hz))

/-- Assemble the finite table using the narrowed endpoint residuals and the middle-row bounds. -/
theorem twoGroupCountsBelow_256_of_highScalarThirtyTwo_endpoint_residuals
    (hfirst : ∀ n, 47 ≤ n → n ≤ 51 → FiniteDyadicHighScalarThirtyTwoResidualBudget n)
    (hmiddle : ∀ n, 52 ≤ n → n ≤ 254 → g (2 ^ n) ^ 4 ≤ 2 ^ twoGroupBound n)
    (hlast : gWith Table255HighScalarThirtyTwoResidual (2 ^ 255) ≤
      2 ^ 1204457 - 2 ^ 1199876 - 2 ^ 1201876 - 2 ^ 1193553 - 2 ^ 1195405 - 2 ^ 1204411 -
        2 ^ 1204377) : TwoGroupCountsBelow 256 := by
  intro n hn _ hn'
  by_cases hearly : n ≤ 51
  · exact twoGroupCount_of_finiteDyadicHighScalarThirtyTwoResidualBudget hn hearly (hfirst n hn hearly)
  by_cases hlastRow : n = 255
  · subst n
    exact twoGroupBound_255_of_highScalarThirtyTwo_residual noncentralSecondLayerAndThirdLayerOrderTwo_count_row255_le hlast
  · exact hmiddle n (by omega) (by omega)

/-- Assemble all 209 finite rows with both counted central elementary families
removed from the middle-row residual. -/
theorem twoGroupCountsBelow_256_of_highScalarThirtyTwo_residual_rows
    (hfirst : ∀ n, 47 ≤ n → n ≤ 51 → FiniteDyadicHighScalarThirtyTwoResidualBudget n)
    (hmiddle : ∀ n, 52 ≤ n → n ≤ 254 →
      gWith (fun G => ¬ HasNoncentralSecondLayerAndCentralElementaryThirdLayerOrderSixteen G ∧
          ¬ HasCentralElementaryThirdLayerScalarAtLeast 4 5 G) (2 ^ n) +
        (2 ^ (twoGroupBound n / 4 - 47) + 2 ^ (twoGroupBound n / 4 - 81)) ≤
        2 ^ (twoGroupBound n / 4))
    (hlast : gWith Table255HighScalarThirtyTwoResidual (2 ^ 255) ≤
      2 ^ 1204457 - 2 ^ 1199876 - 2 ^ 1201876 - 2 ^ 1193553 - 2 ^ 1195405 - 2 ^ 1204411 -
        2 ^ 1204377) : TwoGroupCountsBelow 256 :=
  twoGroupCountsBelow_256_of_highScalarThirtyTwo_endpoint_residuals hfirst
    (fun n hn hn' => twoGroupCount_of_centralElementarySixteen_and_highScalarThirtyTwo_residual
      (by omega) (by omega) (hmiddle n hn hn')) hlast

end Erdos1160

/-- info: 'Erdos1160.twoGroupCountsBelow_256_of_highScalarThirtyTwo_residual_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.twoGroupCountsBelow_256_of_highScalarThirtyTwo_residual_rows

/-- info: 'Erdos1160.twoGroupCount_of_finiteDyadicHighScalarThirtyTwoResidualBudget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.twoGroupCount_of_finiteDyadicHighScalarThirtyTwoResidualBudget

/-- info: 'Erdos1160.twoGroupBound_255_of_highScalarThirtyTwo_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.twoGroupBound_255_of_highScalarThirtyTwo_residual
