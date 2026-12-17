module

public import Erdos1160.HigmanSimsVariableWedgeLeastCore
public import Erdos1160.HigmanSimsRawBreadthPairsUnion

/-!
# Restore the variable-wedge least-core family to the middle-rank count
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

/-- The middle-rank complement after removing the variable-wedge least cores and the breadth and mixed-depth families. -/
def NonabelianMiddleRankAfterVariableWedgeLeastCoreBound (M C : ℕ) : Prop :=
  ∀ n, M ≤ n+1 → (gWith (fun G => NonabelianMiddleRankFamily n G ∧
    ¬Higman.HasSimsVariableWedgeLeastCoreProfile n G ∧
    ¬((Higman.HasSimsSmallCoreUnitTailProfile n G ∨ Higman.HasSimsSmallCoreLongDoubleFourth n G) ∨
      Higman.HasSimsRawBreadthPairs n G ∨ Higman.HasSimsTerminalProjectionWindow n G ∨ Higman.HasSimsCommonFirstDepth n G ∨ Higman.HasSimsHighProjectionDepth n G)) (2^n) : ℝ) ≤
    C*(2:ℝ)^(higmanExponent (n+1)-n)

theorem nonabelianMiddleRankPowerBound_of_variableWedgeLeastCore_remainder {M C : ℕ}
    (h : NonabelianMiddleRankAfterVariableWedgeLeastCoreBound M C) :
    NonabelianMiddleRankPowerBound (max 257 M) (C+2) := by
  intro n hn
  let A := Higman.HasSimsVariableWedgeLeastCoreProfile n
  let B (G : FiniteGrp.{0}) := (Higman.HasSimsSmallCoreUnitTailProfile n G ∨ Higman.HasSimsSmallCoreLongDoubleFourth n G) ∨
    Higman.HasSimsRawBreadthPairs n G ∨ Higman.HasSimsTerminalProjectionWindow n G ∨
    Higman.HasSimsCommonFirstDepth n G ∨ Higman.HasSimsHighProjectionDepth n G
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
  have ha := Higman.gWith_simsVariableWedgeLeastCoreProfile_le_higman (by omega : 100 ≤ n)
  have hb := Higman.gWith_simsSmallCoreTails_or_family_le_higman (by omega : 16 ≤ n) _
    (Higman.gWith_simsRawPairs_or_mixedDepth_le_higman n)
  have hr := h n ((le_max_right 257 M).trans hn)
  calc
    _ ≤ (gWith A (2 ^ n) : ℝ) + gWith B (2 ^ n) + gWith R (2 ^ n) := by exact_mod_cast hc
    _ ≤ _ := (add_le_add (add_le_add ha hb) hr).trans_eq (by push_cast; ring)

end Erdos1160

/--
info: 'Erdos1160.nonabelianMiddleRankPowerBound_of_variableWedgeLeastCore_remainder' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.nonabelianMiddleRankPowerBound_of_variableWedgeLeastCore_remainder
