module

public import Erdos1160.OrderSixtyFourRankThreeRootIsoCheckBlock00
public import Erdos1160.OrderSixtyFourRankThreeRootIsoCheckBlock01
public import Erdos1160.OrderSixtyFourRankThreeRootIsoCheckBlock02
public import Erdos1160.OrderSixtyFourRankThreeRootIsoCheckBlock03
public import Erdos1160.OrderSixtyFourRankThreeRootIsoCheckBlock04
public import Erdos1160.OrderSixtyFourRankThreeRootIsoCheckBlock05
public import Erdos1160.OrderSixtyFourRankThreeRootIsoCheckBlock06
public import Erdos1160.OrderSixtyFourRankThreeRootIsoCheckBlock07
public import Erdos1160.OrderSixtyFourRankThreeRootIsoCheckBlock08
public import Erdos1160.OrderSixtyFourRankThreeRootIsoCheckBlock09
public import Erdos1160.OrderSixtyFourRankThreeRootIsoCheckBlock10
public import Erdos1160.OrderSixtyFourRankThreeRootIsoCheckBlock11
public import Erdos1160.OrderSixtyFourRankThreeRootIsoCheckBlock12
public import Erdos1160.OrderSixtyFourRankThreeRootIsoCheckBlock13
public import Erdos1160.OrderSixtyFourRankThreeRootIsoCheckBlock14
public import Erdos1160.OrderSixtyFourRankThreeRootIsoCheckBlock15
public import Erdos1160.OrderSixtyFourRankThreeRootIsoCheckBlock16
public import Erdos1160.OrderSixtyFourRankThreeRootIsoCheckBlock17
public import Erdos1160.OrderSixtyFourRankThreeRootIsoCheckBlock18
public import Erdos1160.OrderSixtyFourRankThreeRootIsoCheckBlock19
public import Erdos1160.OrderSixtyFourRankThreeRootIsoCheckBlock20
public import Erdos1160.OrderSixtyFourRankThreeRootIsoCheckBlock21
public import Erdos1160.OrderSixtyFourRankThreeRootIsoCheckBlock22
public import Erdos1160.OrderSixtyFourRankThreeRootIsoCheckBlock23

import Mathlib.Tactic.FinCases

/-!
# All nonidentity witnesses pass the group isomorphism check
-/

@[expose] public section

namespace Erdos1160

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem nonidentitySourceIndices :
    order64RankThreeRootIsoNonidentityIndices.toList.map Fin.val =
      (order64RankThreeRootIsomData.toList.zipIdx.filter
        (fun row => row.1.1 != order64RankThreeRepresentativeIndices[row.1.2.1.val]!)).map
          Prod.snd := by
  decide +kernel

private theorem checkedBlock (b : Fin 24)
    (i : Fin (min 25 (580 - b.val * 25))) :
    order64RankThreeRootIsoChecked order64RankThreeRootIsoNonidentityIndices[b.val * 25 + i.val]! := by
  fin_cases b
  · exact order64RankThreeRootIsocheckedBlock00 i
  · exact order64RankThreeRootIsocheckedBlock01 i
  · exact order64RankThreeRootIsocheckedBlock02 i
  · exact order64RankThreeRootIsocheckedBlock03 i
  · exact order64RankThreeRootIsocheckedBlock04 i
  · exact order64RankThreeRootIsocheckedBlock05 i
  · exact order64RankThreeRootIsocheckedBlock06 i
  · exact order64RankThreeRootIsocheckedBlock07 i
  · exact order64RankThreeRootIsocheckedBlock08 i
  · exact order64RankThreeRootIsocheckedBlock09 i
  · exact order64RankThreeRootIsocheckedBlock10 i
  · exact order64RankThreeRootIsocheckedBlock11 i
  · exact order64RankThreeRootIsocheckedBlock12 i
  · exact order64RankThreeRootIsocheckedBlock13 i
  · exact order64RankThreeRootIsocheckedBlock14 i
  · exact order64RankThreeRootIsocheckedBlock15 i
  · exact order64RankThreeRootIsocheckedBlock16 i
  · exact order64RankThreeRootIsocheckedBlock17 i
  · exact order64RankThreeRootIsocheckedBlock18 i
  · exact order64RankThreeRootIsocheckedBlock19 i
  · exact order64RankThreeRootIsocheckedBlock20 i
  · exact order64RankThreeRootIsocheckedBlock21 i
  · exact order64RankThreeRootIsocheckedBlock22 i
  · exact order64RankThreeRootIsocheckedBlock23 i

private theorem checkedNonidentity (j : Fin 580) :
    order64RankThreeRootIsoChecked order64RankThreeRootIsoNonidentityIndices[j.val]! := by
  let b : Fin 24 := ⟨j.val / 25, by omega⟩
  let i : Fin (min 25 (580 - b.val * 25)) :=
    ⟨j.val % 25, by dsimp [b]; omega⟩
  have hindex : b.val * 25 + i.val = j.val := by
    dsimp [b, i]
    omega
  simpa only [hindex] using checkedBlock b i

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
/-- An identity representative requires no isomorphism check. Every other witness is certified. -/
theorem order64RankThreeRootIsochecked_or_same (r : Fin 717) :
    order64RankThreeRootIsoSource r = order64RankThreeRootIsoTarget r ∨ order64RankThreeRootIsoChecked r := by
  by_cases h : order64RankThreeRootIsoSource r = order64RankThreeRootIsoTarget r
  · exact Or.inl h
  · have hr : r ∈ order64RankThreeRootIsoNonidentityIndices.toList := by
      let row := order64RankThreeRootIsomData[r.val]!
      have hz : (row, r.val) ∈ order64RankThreeRootIsomData.toList.zipIdx := by
        apply List.mk_mem_zipIdx_iff_getElem?.mpr
        have hsize : r.val < order64RankThreeRootIsomData.size := r.isLt
        rw [Array.getElem?_toList, Array.getElem?_eq_getElem hsize]
        exact congrArg some (getElem!_pos order64RankThreeRootIsomData r.val hsize).symm
      have hrow : r.val ∈ order64RankThreeRootIsoNonidentityIndices.toList.map Fin.val := by
        rw [nonidentitySourceIndices]
        refine List.mem_map.mpr ⟨(row, r.val), List.mem_filter.mpr ⟨hz, ?_⟩, rfl⟩
        exact bne_iff_ne.mpr h
      obtain ⟨j, hj, hjr⟩ := List.mem_map.mp hrow
      exact (Fin.ext hjr) ▸ hj
    obtain ⟨j, hj, hrow⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp hr)
    have hbound : j < 580 := hj
    have hlookup : order64RankThreeRootIsoNonidentityIndices[j]! = r :=
      (getElem!_pos order64RankThreeRootIsoNonidentityIndices j hj).trans hrow
    exact Or.inr (by simpa only [hlookup] using checkedNonidentity ⟨j, hbound⟩)

end Erdos1160

/-- info: 'Erdos1160.order64RankThreeRootIsochecked_or_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order64RankThreeRootIsochecked_or_same
