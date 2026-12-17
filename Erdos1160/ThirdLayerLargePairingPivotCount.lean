module

public import Erdos1160.ThirdLayerLargePairingCount
public import Erdos1160.ThirdLayerDiagonalPivots
public import Erdos1160.HigmanThirdLayerJacobiPivotCount
public import Erdos1160.HigmanThirdLayerRankOneUnion

@[expose] public section

set_option autoImplicit false

open scoped BigOperators


namespace Erdos1160.Higman

/-- Count actual groups of each diagonal pairing rank using standardized lower pivots. -/
theorem gWith_largeThirdLayerPairing_le_pivot_sum (d k : ℕ) :
    let D := d * (d + 1) / 2
    gWith (fun G => Group.rank G = d ∧ HasLargeThirdLayerPairing G) (2 ^ ((k + 1) + d)) ≤
      ∑ i : ThirdLayerLargeRank d k,
        2 ^ (i.val.val * D - (d.choose 3 - (d - i.val.val).choose 3)) *
          ((D ^ (k - i.val.val) * 2 ^ ((k - i.val.val) * (D - (k - i.val.val)))) *
            (2 ^ D * 2 ^ k)) := by
  classical
  dsimp only
  let P (G : FiniteGrp.{0}) := Group.rank G = d ∧ HasLargeThirdLayerPairing G
  let Q (i : ThirdLayerLargeRank d k) := HasDiagonalJacobiPivotChart d i.property.2
  have hcover (G : FiniteGrp.{0}) (hcard : Nat.card G = 2 ^ ((k + 1) + d)) (hP : P G) :
      ∃ i, Q i G := by
    obtain ⟨hRank, e, c, hc, hRankTwo⟩ := hP
    have hP3 := (Nat.card_congr e.toEquiv).trans (Nat.card_zmod 2)
    obtain ⟨hd, hk⟩ := thirdLayer_dimensions_of_rank_order hcard hRank hP3
    obtain ⟨hrd, hrk, piv, C, hC, hChart, hpiv⟩ :=
      exists_diagonalJacobiPivotChart_of_pairing (IsPGroup.of_card hcard) hd hk e c hc
    exact ⟨⟨⟨_, Nat.lt_succ_of_le hrd⟩, hRankTwo, hrk⟩, C, ⟨hC, piv, hpiv⟩, hChart⟩
  exact (gWith_le_sum_of_order_cover Q hcover).trans
    (Finset.sum_le_sum fun i _ =>
      gWith_diagonalJacobiPivotChart_le (Nat.le_of_lt_succ i.val.isLt) i.property.2)

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_largeThirdLayerPairing_le_pivot_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_largeThirdLayerPairing_le_pivot_sum
