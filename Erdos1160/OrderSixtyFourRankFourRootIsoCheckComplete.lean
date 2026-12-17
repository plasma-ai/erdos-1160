module

public import Erdos1160.OrderSixtyFourRankFourRootIsoCheckBlock00
public import Erdos1160.OrderSixtyFourRankFourRootIsoCheckBlock01
public import Erdos1160.OrderSixtyFourRankFourRootIsoCheckBlock02

import Mathlib.Tactic.FinCases

/-!
# All nonidentity witnesses pass the group isomorphism check
-/

@[expose] public section

namespace Erdos1160

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem nonidentitySourceIndices :
    order64RankFourRootIsoNonidentityIndices.toList =
      (List.finRange 137).filter
        (fun r => order64RankFourRootIsoSource r != order64RankFourRootIsoTarget r) := by
  decide +kernel

private theorem checkedBlock (b : Fin 3)
    (i : Fin (min 25 (69 - b.val * 25))) :
    order64RankFourRootIsoChecked order64RankFourRootIsoNonidentityIndices[b.val * 25 + i.val]! := by
  fin_cases b
  · exact order64RankFourRootIsocheckedBlock00 i
  · exact order64RankFourRootIsocheckedBlock01 i
  · exact order64RankFourRootIsocheckedBlock02 i

private theorem checkedNonidentity (j : Fin 69) :
    order64RankFourRootIsoChecked order64RankFourRootIsoNonidentityIndices[j.val]! := by
  let b : Fin 3 := ⟨j.val / 25, by omega⟩
  let i : Fin (min 25 (69 - b.val * 25)) :=
    ⟨j.val % 25, by dsimp [b]; omega⟩
  have hindex : b.val * 25 + i.val = j.val := by
    dsimp [b, i]
    omega
  simpa only [hindex] using checkedBlock b i

/-- An identity representative requires no isomorphism check. Every other witness is certified. -/
theorem order64RankFourRootIsochecked_or_same (r : Fin 137) :
    order64RankFourRootIsoSource r = order64RankFourRootIsoTarget r ∨ order64RankFourRootIsoChecked r := by
  by_cases h : order64RankFourRootIsoSource r = order64RankFourRootIsoTarget r
  · exact Or.inl h
  · have hr : r ∈ order64RankFourRootIsoNonidentityIndices.toList := by
      rw [nonidentitySourceIndices, List.mem_filter]
      exact ⟨List.mem_finRange r, by simpa only [bne_iff_ne] using h⟩
    obtain ⟨j, hj, hrow⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp hr)
    have hbound : j < 69 := hj
    have hlookup : order64RankFourRootIsoNonidentityIndices[j]! = r :=
      (getElem!_pos order64RankFourRootIsoNonidentityIndices j hj).trans hrow
    exact Or.inr (by simpa only [hlookup] using checkedNonidentity ⟨j, hbound⟩)

end Erdos1160

/-- info: 'Erdos1160.order64RankFourRootIsochecked_or_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order64RankFourRootIsochecked_or_same
