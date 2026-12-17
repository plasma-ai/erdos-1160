module

public import Erdos1160.HigmanSimsZeroBreadthExcess
public import Erdos1160.HigmanSimsMultipleExcessSmallBreadth
public import Erdos1160.HigmanSimsSingleExcessHighBreadth
public import Erdos1160.PowerSplit

/-!
# An effective upper bound for groups of order a power of two
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

open Higman

/-- All total breadths of the critical profile are covered by the two existing counts. -/
theorem not_parityMiddleRankRemainder {m : ℕ} {G : FiniteGrp.{0}} (hG : Nat.card G=2^m)
    (hm : 6000000000000≤m) : ¬ ParityMiddleRankRemainder m G := by
  intro h
  let : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
  let d := Group.rank G
  obtain ⟨_,P,W,_,_,hx,hz,hlo,hhi,htri⟩ := h.exists_criticalProfile hG hm
  have hc : 3≤m := by omega
  by_cases hlarge : 37≤P.totalBreadth
  · have he := W.positiveExcess_exponent_le_of_highBreadth (by omega : 1≤P.firstExcess) hc hz hlo hhi htri hlarge
    have hz' : 1000000000000≤m-d := hz
    have hd : d≤m := by omega
    exact h.2 ⟨⟨d,by omega⟩,⟨⟨m,by omega⟩,hc⟩,P,W,Or.inl he⟩
  have hwin : SimsFirstHeightWindow P := by
    by_cases hzero : P.totalBreadth=0
    · exact W.firstHeightWindow_of_zeroBreadth_twoExcess hG rfl hc hz hlo hhi hx hzero
    · exact W.firstHeightWindow_of_multipleExcess_smallBreadth hx hc hz hlo (by omega)
        (by omega) (by omega) htri
  exact h.1.1.1.2.2 (Or.inr (Or.inr (Or.inr (Or.inl ⟨d,m,P,⟨W⟩,le_rfl,hwin⟩))))

/-- The two pooled allowances suffice for all nonabelian middle-rank groups. -/
theorem nonabelianMiddleRankPowerBound_effective : NonabelianMiddleRankPowerBound 6000000000001 2 := by
  apply nonabelianMiddleRankPowerBound_of_parity_remainder (M := 6000000000001) (C := 0)
  intro n hn
  have hempty : {G : FiniteGrp.{0} | Nat.card G=2^n ∧ ParityMiddleRankRemainder n G}=∅ := by
    apply Set.not_nonempty_iff_eq_empty.mp
    rintro ⟨G,hG,hR⟩
    exact not_parityMiddleRankRemainder hG (by omega) hR
  simp only [gWith,hempty,Set.image_empty,Set.ncard_empty,Nat.cast_zero,zero_mul,le_refl]

/-- The full 2-group count is at most nine times the effective Higman allowance. -/
theorem powerUpperBound_effective : PowerUpperBound 6000000000001 9 :=
  powerUpperBound_of_nonabelian (C := 8) (by decide) (nonabelianPowerBound_of_middleRank (C := 2) (by decide)
    nonabelianMiddleRankPowerBound_effective)

end Erdos1160

/--
info: 'Erdos1160.powerUpperBound_effective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.powerUpperBound_effective
