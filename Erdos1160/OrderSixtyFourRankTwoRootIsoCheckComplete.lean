module

public import Erdos1160.OrderSixtyFourRankTwoRootIsoCheckBlock00
public import Erdos1160.OrderSixtyFourRankTwoRootIsoCheckBlock01
public import Erdos1160.OrderSixtyFourRankTwoRootIsoCheckBlock02
public import Erdos1160.OrderSixtyFourRankTwoRootIsoCheckBlock03
public import Erdos1160.OrderSixtyFourRankTwoRootIsoCheckBlock04
public import Erdos1160.OrderSixtyFourRankTwoRootIsoCheckBlock05
public import Erdos1160.OrderSixtyFourRankTwoRootIsoCheckBlock06

import Mathlib.Tactic.FinCases

/-!
# All nonidentity witnesses pass the group isomorphism check
-/

@[expose] public section

namespace Erdos1160

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem nonidentitySourceIndices :
    order64RankTwoRootIsoNonidentityIndices.toList =
      (List.finRange 205).filter
        (fun r => order64RankTwoRootIsoSource r != order64RankTwoRootIsoTarget r) := by
  decide +kernel

private theorem checkedBlock (b : Fin 7)
    (i : Fin (min 25 (152 - b.val * 25))) :
    order64RankTwoRootIsoChecked order64RankTwoRootIsoNonidentityIndices[b.val * 25 + i.val]! := by
  fin_cases b
  · exact order64RankTwoRootIsocheckedBlock00 i
  · exact order64RankTwoRootIsocheckedBlock01 i
  · exact order64RankTwoRootIsocheckedBlock02 i
  · exact order64RankTwoRootIsocheckedBlock03 i
  · exact order64RankTwoRootIsocheckedBlock04 i
  · exact order64RankTwoRootIsocheckedBlock05 i
  · exact order64RankTwoRootIsocheckedBlock06 i

private theorem checkedNonidentity (j : Fin 152) :
    order64RankTwoRootIsoChecked order64RankTwoRootIsoNonidentityIndices[j.val]! := by
  let b : Fin 7 := ⟨j.val / 25, by omega⟩
  let i : Fin (min 25 (152 - b.val * 25)) :=
    ⟨j.val % 25, by dsimp [b]; omega⟩
  have hindex : b.val * 25 + i.val = j.val := by
    dsimp [b, i]
    omega
  simpa only [hindex] using checkedBlock b i

/-- An identity representative requires no isomorphism check. Every other witness is certified. -/
theorem order64RankTwoRootIsochecked_or_same (r : Fin 205) :
    order64RankTwoRootIsoSource r = order64RankTwoRootIsoTarget r ∨ order64RankTwoRootIsoChecked r := by
  by_cases h : order64RankTwoRootIsoSource r = order64RankTwoRootIsoTarget r
  · exact Or.inl h
  · have hr : r ∈ order64RankTwoRootIsoNonidentityIndices.toList := by
      rw [nonidentitySourceIndices, List.mem_filter]
      exact ⟨List.mem_finRange r, by simpa only [bne_iff_ne] using h⟩
    obtain ⟨j, hj, hrow⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp hr)
    have hbound : j < 152 := hj
    have hlookup : order64RankTwoRootIsoNonidentityIndices[j]! = r :=
      (getElem!_pos order64RankTwoRootIsoNonidentityIndices j hj).trans hrow
    exact Or.inr (by simpa only [hlookup] using checkedNonidentity ⟨j, hbound⟩)

end Erdos1160

/-- info: 'Erdos1160.order64RankTwoRootIsochecked_or_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order64RankTwoRootIsochecked_or_same
