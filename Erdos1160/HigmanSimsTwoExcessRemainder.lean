module

public import Erdos1160.HigmanSimsTwoExcessCharts
public import Erdos1160.HigmanSimsWedgeCoreRemainder
import all Erdos1160.RefinedBounds

/-! # The finite middle-rank count with at most one excess bit -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

open Higman

/-- At large exponents the remaining abelianization has at most one excess bit.
Once the binary first layer has also been counted, it has exactly one. -/
def AtMostOneExcessMiddleRankRemainder (m : ℕ) (G : FiniteGrp.{0}) : Prop :=
  let a := (Nat.card (Abelianization G)).log2
  WedgeCoreHeightRemainder m G ∧ (6291456≤m → a≤Group.rank G+1) ∧
    (60000000000≤m → a=Group.rank G+1)

/-- The reduction to at most one excess bit uses the existing logarithmic allowance. -/
theorem powerUpperBound_257_sixteen_of_at_most_one_excess
    (h : ∀ n, 256≤n → n<3007000000000 →
      (gWith (AtMostOneExcessMiddleRankRemainder n) (2^n):ℝ) ≤ 7*(2:ℝ)^(higmanExponent (n+1)-n)) :
    PowerUpperBound 257 16 := by
  apply powerUpperBound_257_sixteen_of_wedge_core_height
  intro m hm hcut
  apply le_trans _ (h m hm hcut)
  apply (Nat.cast_le (α := ℝ)).mpr (Higman.gWith_le_of_order_cover ?_)
  intro G hG hR
  let : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
  have h32 : OrdinaryThirdAtLeastThirtyTwoRemainder m G := hR.1.1
  have h8 : OrdinaryThirdAtLeastEightRemainder m G := h32.1.1
  have hthin : ThinSecondMiddleRankRemainder m G := h8.1.1
  have hdeep : DeepOrdinaryThirdMiddleRankRemainder m G := hthin.1
  have hp : ParityMiddleRankRemainder m G := hdeep.1.1
  let d := Group.rank G
  let z := m-d
  let a := (Nat.card (Abelianization G)).log2
  have hupper (hn : 6291456≤m) : a≤d+1 := by
    have hmid := hp.1.1.1.1.2.1
    have hmz : m≤6*z := by dsimp only [d,z]; omega
    have hz : 1048576≤z := by omega
    have hd : 5*z<3*d := by
      by_contra! hlow
      exact hp.2 (hasSimsParityRankBudgetProfile_of_lowRank hG rfl (by omega) hz hlow)
    by_contra! hex
    exact hdeep.2.1 (hasSimsLogProfile_of_two_excess hG (by change 30000≤z; omega) hd.le
      (by change d+2≤a; omega))
  refine ⟨hR,hupper,?_⟩
  intro hn
  have hlowR : LowRankMiddleRankRemainder m G := hp.1.1
  have hA := hlowR.lt_card_abelianization hG hn
  obtain ⟨_,⟨C⟩⟩ := exists_simsPrescribedChart (IsPGroup.of_card hG)
  obtain ⟨P,W,_,_,_,_,_⟩ := C.exists_outerProfile hG (d := d) rfl (C.weight_le_of_card hG)
  rw [W.card_abelianization] at hA
  have hgt : d<P.height 1 := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp hA
  have ha : a=P.height 1 := by dsimp only [a]; rw [W.card_abelianization,Nat.log2_two_pow]
  change a=d+1
  have := hupper (by omega)
  omega

end Erdos1160

/-- info: 'Erdos1160.powerUpperBound_257_sixteen_of_at_most_one_excess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.powerUpperBound_257_sixteen_of_at_most_one_excess
