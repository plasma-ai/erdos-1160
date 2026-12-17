module

public import Erdos1160.HigmanSimsLowRankUnion
public import Erdos1160.HigmanSimsHighRankBinaryExhaustion
import all Erdos1160.RefinedBounds

/-!
# The middle-rank remainder after pooling the lower ranks
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

open Higman

/-- Groups left after the two families in the fourth-height bound and the
full low-rank profile count. -/
def LowRankMiddleRankRemainder (m : ℕ) (G : FiniteGrp.{0}) : Prop :=
  FourthHeightMiddleRankRemainder m G ∧ ¬ HasSimsRankBudgetProfile m G

/-- The count still needed of the unclassified middle ranks. -/
def NonabelianMiddleRankAfterLowRankBound (M C : ℕ) : Prop :=
  ∀ n, M ≤ n+1 → (gWith (LowRankMiddleRankRemainder n) (2^n) : ℝ) ≤ C*(2:ℝ)^(higmanExponent (n+1)-n)

theorem nonabelianMiddleRankPowerBound_of_lowRank_remainder {M C : ℕ}
    (h : NonabelianMiddleRankAfterLowRankBound M C) :
    NonabelianMiddleRankPowerBound (max 257 M) (C+2) := by
  let O (n : ℕ) (G : FiniteGrp.{0}) :=
    HasSimsOrderedMixedProfile n G ∨ HasSimsFirstHeightProfile n G ∨ HasSimsRawBreadthPairs n G ∨
    HasSimsTerminalProjectionWindow n G ∨ HasSimsCommonFirstDepth n G ∨ HasSimsHighProjectionDepth n G
  let B (n : ℕ) (G : FiniteGrp.{0}) :=
    (HasSimsSmallCoreUnitTailProfile n G ∨ HasSimsSmallCoreLongDoubleFourth n G) ∨
      HasSimsFourthHeightAtFour n G ∨ O n G
  refine nonabelianMiddleRankPowerBound_of_two_counted_families HasSimsRankBudgetProfile B
    (fun n hn => gWith_simsRankBudgetProfile_le_higman (by omega : 100 ≤ n)) ?_ ?_
  · intro n hn
    apply gWith_simsSmallCoreTails_or_family_le_higman_of_double (by omega : 16 ≤ n)
      (fun G => HasSimsFourthHeightAtFour n G ∨ O n G)
    have hc := gWith_le_add_of_cover (2^n) (P := fun G => HasSimsFourthHeightAtFour n G ∨ O n G)
      (Q := HasSimsFourthHeightAtFour n) (R := O n) (fun _ hG => hG)
    calc
      _ ≤ (gWith (HasSimsFourthHeightAtFour n) (2^n) : ℝ)+gWith (O n) (2^n) := by exact_mod_cast hc
      _ ≤ _ := (add_le_add (gWith_simsFourthHeightAtFour_le_higman n)
        (gWith_simsOrderedSites_or_firstHeight_or_mixedDepth_le_higman n)).trans_eq (by ring)
  · intro n hn
    refine le_trans ?_ (h n hn)
    apply (Nat.cast_le (α := ℝ)).mpr (gWith_le_of_order_cover ?_)
    rintro G hG ⟨hmid,ha,hb⟩
    exact ⟨⟨hmid,fun hold => ha (hasSimsRankBudgetProfile_of_offCritical_or_variableWedge hG hold),hb⟩,ha⟩

/-- In the pooled remainder, every binary-first chart eventually has rank
strictly below one third of the order exponent plus the constant slack. -/
theorem LowRankMiddleRankRemainder.not_binary_of_rank {m d c : ℕ}
    {P : SimsOuterProfile m d c} {G : FiniteGrp.{0}} [Group.IsNilpotent G]
    (h : LowRankMiddleRankRemainder m G) (W : P.Witness G) (S : SimsPrescribedFirstSecond G)
    (hcore : P.coreSize = S.flag.length) (hcard : Nat.card G = 2^m) (hc : 3 ≤ c) (hcm : c ≤ m)
    (hd : Group.rank G = d) (hz : 10000000000 ≤ m-d) (hrank : m+16384 ≤ 3*d) :
    ¬ (∀ j, P.radixExponent 1 j = 1) := by
  by_cases hi : 5*(m-d) ≤ 3*d
  · exact h.1.not_binary_of_high_rank W S hcore hcard hc hcm hd hz hi
  · intro h₁
    exact h.2 (hasSimsRankBudgetProfile_of_binaryLowRank W S hcore (by omega) hc hcm h₁
      (by omega) (by omega) (by omega))

/-- Every chart of an eventual surviving middle-rank group has positive
first-layer excess. -/
theorem LowRankMiddleRankRemainder.not_binary {m d c : ℕ}
    {P : SimsOuterProfile m d c} {G : FiniteGrp.{0}} [Group.IsNilpotent G]
    (h : LowRankMiddleRankRemainder m G) (W : P.Witness G) (S : SimsPrescribedFirstSecond G)
    (hcore : P.coreSize = S.flag.length) (hcard : Nat.card G = 2^m) (hc : 3 ≤ c) (hcm : c ≤ m)
    (hd : Group.rank G = d) (hz : 10000000000 ≤ m-d) :
    ¬ (∀ j, P.radixExponent 1 j = 1) := by
  by_cases hi : 5*(m-d) ≤ 3*d
  · exact h.1.not_binary_of_high_rank W S hcore hcard hc hcm hd hz hi
  · exact fun h₁ => h.2 (hasSimsRankBudgetProfile_of_binary_below W S hcore hcard hd hc hcm h₁ (by omega) (by omega))

end Erdos1160

/--
info: 'Erdos1160.nonabelianMiddleRankPowerBound_of_lowRank_remainder' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.nonabelianMiddleRankPowerBound_of_lowRank_remainder

/--
info: 'Erdos1160.LowRankMiddleRankRemainder.not_binary_of_rank' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.LowRankMiddleRankRemainder.not_binary_of_rank

/--
info: 'Erdos1160.LowRankMiddleRankRemainder.not_binary' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.LowRankMiddleRankRemainder.not_binary
