module

public import Erdos1160.HigmanSimsVariableHeightCharts
import all Erdos1160.RefinedBounds

/-! # The remaining ordinary third height grows with the rank complement -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

open Higman

/-- Above rank complement 3071, the uncounted third subgroup has logarithmic order
strictly greater than one quarter of the square root of the complement. -/
def OrdinaryThirdVariableHeightRemainder (m : ℕ) (G : FiniteGrp.{0}) : Prop :=
  OrdinaryThirdAtLeastThirtyTwoRemainder m G ∧
  (m-Group.rank G<3072 ∨ m-Group.rank G<16*((Nat.card ((⊤ : Subgroup G).lowerCentralSeries 2)).log2)^2)

/-- The variable-height exclusion preserves the seven allowances in the finite middle-rank premise. -/
theorem powerUpperBound_257_sixteen_of_ordinary_third_variable_height
    (h : ∀ n, 256≤n → n<3007000000000 →
      (gWith (OrdinaryThirdVariableHeightRemainder n) (2^n):ℝ) ≤ 7*(2:ℝ)^(higmanExponent (n+1)-n)) :
    PowerUpperBound 257 16 := by
  apply powerUpperBound_257_sixteen_of_ordinary_third_at_least_thirtytwo
  intro n hn hcut
  apply le_trans _ (h n hn hcut)
  apply (Nat.cast_le (α := ℝ)).mpr (Higman.gWith_le_of_order_cover ?_)
  intro G hG hR
  refine ⟨hR,?_⟩
  by_contra! hfail
  have ht : 5≤(Nat.card ((⊤ : Subgroup G).lowerCentralSeries 2)).log2 :=
    (Nat.le_log2 Nat.card_pos.ne').mpr hR.2.2
  exact hR.2.1 (hasSimsSubsetLogProfile_of_variable_third_height hG hfail.1 (by omega) hfail.2)

end Erdos1160

/-- info: 'Erdos1160.powerUpperBound_257_sixteen_of_ordinary_third_variable_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.powerUpperBound_257_sixteen_of_ordinary_third_variable_height
