module

public import Erdos1160.HigmanSimsBreadthTwoUnion
public import Erdos1160.HigmanSimsFirstHeightUnion
public import Erdos1160.SimsTerminalMiddleRankRemainder
import all Erdos1160.RefinedBounds

/-!
# Remove the counted fourth-height family from the middle-rank remainder
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

open Higman

/-- Middle-rank groups left after counting the fourth-height family alongside
the ordered mixed, depth, least-core and small-tail families. -/
def FourthHeightMiddleRankRemainder (m : ℕ) (G : FiniteGrp.{0}) : Prop :=
  NonabelianMiddleRankFamily m G ∧
    ¬ (HasSimsOffCriticalBinaryProfile m G ∨ HasSimsVariableWedgeLeastCoreProfile m G) ∧
    ¬ ((HasSimsSmallCoreUnitTailProfile m G ∨ HasSimsSmallCoreLongDoubleFourth m G) ∨
      HasSimsFourthHeightAtFour m G ∨ HasSimsOrderedMixedProfile m G ∨ HasSimsFirstHeightProfile m G ∨
      HasSimsRawBreadthPairs m G ∨ HasSimsTerminalProjectionWindow m G ∨
      HasSimsCommonFirstDepth m G ∨ HasSimsHighProjectionDepth m G)

/-- Every near-critical binary least-core chart left in the fourth-height
remainder has total breadth three or four. -/
theorem FourthHeightMiddleRankRemainder.nearCritical_breadth {m d c : ℕ}
    {P : SimsOuterProfile m d c} {G : FiniteGrp.{0}} [Group.IsNilpotent G]
    (h : FourthHeightMiddleRankRemainder m G) (W : P.Witness G) (S : SimsPrescribedFirstSecond G)
    (hcore : P.coreSize = S.flag.length) (hcard : Nat.card G = 2^m) (hc : 3 ≤ c) (hcm : c ≤ m)
    (h₁ : ∀ j, P.radixExponent 1 j = 1) (hz : 1048576 ≤ m-d)
    (hlo : 199*(m-d) ≤ 100*d) (hhi : 10*d ≤ 21*(m-d)) :
    P.totalBreadth = 3 ∨ P.totalBreadth = 4 := by
  obtain ⟨hG, hA, hB⟩ := h
  have hold : ¬ (HasSimsOrderedMixedProfile m G ∨ HasSimsRawBreadthPairs m G ∨
      HasSimsVariableWedgeLeastCoreProfile m G) := by
    rintro (ho | hr | hv)
    · exact hB (Or.inr (Or.inr (Or.inl ho)))
    · exact hB (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr)))))
    · exact hA (Or.inr hv)
  obtain ⟨_, hfour, _, hh⟩ :=
    W.nearCritical_bounds_of_orderedMixed_remainder S hcore hcard hc hcm h₁ hz hlo hhi hG hold
  by_cases hb : P.totalBreadth ≤ 2
  · rcases W.nearCritical_breadthTwo_cover S hcore hcard hc h₁ hb hz (by omega) hhi hh hG with hd | hf | hl
    · exact (hB (Or.inl (Or.inr hd.longDoubleFourth))).elim
    · exact (hB (Or.inr (Or.inl hf))).elim
    · exact (hA (Or.inr hl.twoWedge.variableWedge)).elim
  · omega

/-- The count required of the residual middle ranks after the fourth-height union. -/
def NonabelianMiddleRankAfterFourthHeightBound (M C : ℕ) : Prop :=
  ∀ n, M ≤ n+1 → (gWith (FourthHeightMiddleRankRemainder n) (2^n) : ℝ) ≤
    C*(2:ℝ)^(higmanExponent (n+1)-n)

theorem nonabelianMiddleRankPowerBound_of_fourthHeight_remainder {M C : ℕ}
    (h : NonabelianMiddleRankAfterFourthHeightBound M C) :
    NonabelianMiddleRankPowerBound (max 257 M) (C+2) := by
  let A (n : ℕ) (G : FiniteGrp.{0}) :=
    HasSimsOffCriticalBinaryProfile n G ∨ HasSimsVariableWedgeLeastCoreProfile n G
  let O (n : ℕ) (G : FiniteGrp.{0}) :=
    HasSimsOrderedMixedProfile n G ∨ HasSimsFirstHeightProfile n G ∨ HasSimsRawBreadthPairs n G ∨
    HasSimsTerminalProjectionWindow n G ∨ HasSimsCommonFirstDepth n G ∨ HasSimsHighProjectionDepth n G
  let B (n : ℕ) (G : FiniteGrp.{0}) :=
    (HasSimsSmallCoreUnitTailProfile n G ∨ HasSimsSmallCoreLongDoubleFourth n G) ∨
      HasSimsFourthHeightAtFour n G ∨ O n G
  refine nonabelianMiddleRankPowerBound_of_two_counted_families A B
    (fun n hn => gWith_simsOffCritical_or_variableWedge_le_higman (by omega : 100 ≤ n)) ?_ h
  intro n hn
  apply gWith_simsSmallCoreTails_or_family_le_higman_of_double (by omega : 16 ≤ n)
    (fun G => HasSimsFourthHeightAtFour n G ∨ O n G)
  have hc := gWith_le_add_of_cover (2^n) (P := fun G => HasSimsFourthHeightAtFour n G ∨ O n G)
    (Q := HasSimsFourthHeightAtFour n) (R := O n) (fun _ hG => hG)
  calc
    _ ≤ (gWith (HasSimsFourthHeightAtFour n) (2^n) : ℝ) + gWith (O n) (2^n) := by exact_mod_cast hc
    _ ≤ _ := (add_le_add (gWith_simsFourthHeightAtFour_le_higman n)
      (gWith_simsOrderedSites_or_firstHeight_or_mixedDepth_le_higman n)).trans_eq (by ring)

end Erdos1160

/--
info: 'Erdos1160.nonabelianMiddleRankPowerBound_of_fourthHeight_remainder' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.nonabelianMiddleRankPowerBound_of_fourthHeight_remainder

/--
info: 'Erdos1160.FourthHeightMiddleRankRemainder.nearCritical_breadth' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.FourthHeightMiddleRankRemainder.nearCritical_breadth
