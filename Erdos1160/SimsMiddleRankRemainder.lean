module

public import Erdos1160.HigmanSimsLongDoubleFourth
public import Erdos1160.RefinedBounds

import Erdos1160.HigmanThirdLayerRankOneUnion

/-!
# Remove counted Sims profiles from the middle-rank estimate
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace Erdos1160

/-- The middle-rank groups outside the large-core and small-core Sims
families with effective Higman bounds. -/
def NonabelianMiddleRankAfterSimsProfileBound (M C : ℕ) : Prop :=
  ∀ n, M ≤ n + 1 →
    (gWith (fun G => NonabelianMiddleRankFamily n G ∧
      ¬ Higman.HasSimsLargeLeastCoreProfile n G ∧
      ¬ (Higman.HasSimsSmallCoreUnitTailProfile n G ∨ Higman.HasSimsSmallCoreLongDoubleFourth n G))
      (2 ^ n) : ℝ) ≤ C * (2 : ℝ) ^ (higmanExponent (n + 1) - n)

/-- The two counted Sims families each consume one unit of the constant. -/
theorem nonabelianMiddleRankPowerBound_of_simsProfile_remainder {M C : ℕ}
    (h : NonabelianMiddleRankAfterSimsProfileBound M C) :
    NonabelianMiddleRankPowerBound (max 257 M) (C + 2) := by
  intro n hn
  let A := Higman.HasSimsLargeLeastCoreProfile n
  let B (G : FiniteGrp.{0}) := Higman.HasSimsSmallCoreUnitTailProfile n G ∨ Higman.HasSimsSmallCoreLongDoubleFourth n G
  let R := fun G => NonabelianMiddleRankFamily n G ∧ ¬ A G ∧ ¬ B G
  let K : Fin 3 → FiniteGrp.{0} → Prop := ![A, B, R]
  have hc : gWith (NonabelianMiddleRankFamily n) (2 ^ n) ≤
      gWith A (2 ^ n) + gWith B (2 ^ n) + gWith R (2 ^ n) := by
    have hs := Higman.gWith_le_sum_of_order_cover K (P := NonabelianMiddleRankFamily n) (n := 2 ^ n) (by
      intro G _ hg
      by_cases ha : A G
      · exact ⟨0, ha⟩
      by_cases hb : B G
      · exact ⟨1, hb⟩
      · exact ⟨2, hg, ha, hb⟩)
    simpa [K, Fin.sum_univ_three, add_assoc] using hs
  have hcut : 257 ≤ n + 1 := (le_max_left 257 M).trans hn
  have ha := Higman.gWith_simsLargeLeastCoreProfile_le_higman (by omega : 100 ≤ n)
  have hb := Higman.gWith_simsSmallCoreUnitTail_or_longDoubleFourth_le_higman n
  have hr := h n ((le_max_right 257 M).trans hn)
  calc
    _ ≤ (gWith A (2 ^ n) : ℝ) + gWith B (2 ^ n) + gWith R (2 ^ n) := by exact_mod_cast hc
    _ ≤ _ := (add_le_add (add_le_add ha hb) hr).trans_eq (by push_cast; ring)

end Erdos1160
