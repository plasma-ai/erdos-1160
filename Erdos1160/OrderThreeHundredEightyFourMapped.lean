module

public import Erdos1160.OrderThreeHundredEightyFourOfMappedRoots
public import Erdos1160.OrderSixtyFourRankThreeRootIsoCheckComplete
public import Erdos1160.OrderSixtyFourRankFourRootIsoCheckComplete
public import Erdos1160.OrderSixtyFourRankThreeRepresentativePivots
public import Erdos1160.Order512RankFourRepresentativePivots

/-!
# The order-384 bound from verified quotient representatives
-/

@[expose] public section

namespace Erdos1160

set_option maxRecDepth 16000 in
private theorem checkedRankThreeRootMaps :
    Order128RootMapsChecked order128RankThreeRepresentative
      order64RankThreeRootIsomData order64RankThreeRootInverseData := by
  intro r
  have hlen : order64RankThreeRootIsomData.size = 717 := by decide +kernel
  let r' : Fin 717 := ⟨r.val, by rw [← hlen]; exact r.isLt⟩
  let row := order64RankThreeRootIsomData[r.val]
  have hentry : order64RankThreeRootIsomData[r'.val]! = row :=
    getElem!_pos order64RankThreeRootIsomData r.val r.isLt
  have hmaps : row.1 = order64RankThreeRepresentativeIndices[row.2.1.val]! ∨
      (order128Certificate row.1).RootIsoCheck (order128RankThreeRepresentative row.2.1)
        row.2.2 order64RankThreeRootInverseData[r.val]! := by
    simpa only [order64RankThreeRootIsoSource, order64RankThreeRootIsoTarget,
      order64RankThreeRootIsoChecked, order128RankThreeRepresentative, hentry, r'] using
      order64RankThreeRootIsochecked_or_same r'
  exact hmaps.imp (congrArg order128Certificate) id

set_option maxRecDepth 16000 in
private theorem checkedRankFourRootMaps :
    Order128RootMapsChecked order128RankFourRepresentative
      order64RankFourRootIsomData order64RankFourRootInverseData := by
  intro r
  have hlen : order64RankFourRootIsomData.size = 137 := by decide +kernel
  let r' : Fin 137 := ⟨r.val, by rw [← hlen]; exact r.isLt⟩
  let row := order64RankFourRootIsomData[r.val]
  have hentry : order64RankFourRootIsomData[r'.val]! = row :=
    getElem!_pos order64RankFourRootIsomData r.val r.isLt
  have hmaps : row.1 = order64RankFourRepresentativeIndices[row.2.1.val]! ∨
      (order128Certificate row.1).RootIsoCheck (order128RankFourRepresentative row.2.1)
        row.2.2 order64RankFourRootInverseData[r.val]! := by
    simpa only [order64RankFourRootIsoSource, order64RankFourRootIsoTarget,
      order64RankFourRootIsoChecked, order128RankFourRepresentative, hentry, r'] using
      order64RankFourRootIsochecked_or_same r'
  exact hmaps.imp (congrArg order128Certificate) id

/-- There are at most 5716431 isomorphism classes of groups of order 384. -/
theorem g_three_hundred_eighty_four_le_mapped : g 384 ≤ 5716431 :=
  g_three_hundred_eighty_four_le_of_mapped_root_checks checkedRankThreeRootMaps
    rankThree64PivotCertificates_checked checkedRankFourRootMaps rankFour64RepresentativePivots_checked

/-- info: 'Erdos1160.g_three_hundred_eighty_four_le_mapped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_three_hundred_eighty_four_le_mapped

end Erdos1160
