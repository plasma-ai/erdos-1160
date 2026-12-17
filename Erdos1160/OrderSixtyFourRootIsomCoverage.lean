module

public import Erdos1160.OrderOneHundredTwentyEightCertificates
public import Erdos1160.OrderSixtyFourColumns
public import Erdos1160.OrderSixtyFourOrbitCertificates
public import Erdos1160.OrderSixtyFourRankFourRootIsomData
public import Erdos1160.OrderSixtyFourRankThreeRootIsomData

import all Erdos1160.OrderOneHundredTwentyEightMiddleRankCount

/-!
# Coverage of the root isomorphism witness lists

The order-128 certificates index each required order-64 root. The source
indices in the isomorphism witness lists select exactly the required ranks.
-/

@[expose] public section

namespace Erdos1160

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem order64RankThreeRootSourceIndices :
    order64RankThreeRootIsomData.toList.map Prod.fst =
      (List.finRange 1060).filter
        (fun j => order64ChartRank (order128Certificate j).parentIndex == 3) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem order64RankFourRootSourceIndices :
    order64RankFourRootIsomData.toList.map Prod.fst =
      (List.finRange 1060).filter
        (fun j => order64ChartRank (order128Certificate j).parentIndex == 4) := by
  decide +kernel

private theorem order64_root_isom_source_cover {n d : Nat}
    (data : Array (Fin 1060 × Fin n × Nat))
    (hdata : data.toList.map Prod.fst = (List.finRange 1060).filter
      (fun j => order64ChartRank (order128Certificate j).parentIndex == d))
    (i : Fin 90) (k : Nat) (hi : order64ChartRank i = d)
    (hk : k ∈ (order64OrbitChart i).nonsplitRoots) :
    ∃ r : Fin data.size,
      (order128Certificate (data[r.val]).1).parentIndex = i ∧
      (order128Certificate (data[r.val]).1).parentRoot = k := by
  obtain ⟨j, hjParent, hjRoot⟩ := rank_root_cover i k hi hk
  have hsource : j.val ∈ data.toList.map Prod.fst := by
    rw [hdata, List.mem_filter]
    exact ⟨List.mem_finRange j.val, beq_iff_eq.mpr j.property⟩
  obtain ⟨row, hrow, hindex⟩ := List.mem_map.mp hsource
  obtain ⟨r, hr, heq⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp hrow)
  have hsourceIndex : (data[r]'hr).1 = j.val :=
    (congrArg Prod.fst heq).trans hindex
  refine ⟨⟨r, hr⟩, ?_, ?_⟩
  · simpa only [hsourceIndex] using hjParent
  · simpa only [hsourceIndex] using hjRoot

/-- The rank-three witness list names every required order-64 quotient root. -/
theorem order64_rank_three_root_isom_source_cover (i : Fin 90) (k : Nat)
    (hi : order64ChartRank i = 3) (hk : k ∈ (order64OrbitChart i).nonsplitRoots) :
    ∃ r : Fin order64RankThreeRootIsomData.size,
      (order128Certificate (order64RankThreeRootIsomData[r.val]).1).parentIndex = i ∧
      (order128Certificate (order64RankThreeRootIsomData[r.val]).1).parentRoot = k :=
  order64_root_isom_source_cover _ order64RankThreeRootSourceIndices i k hi hk

/-- The rank-four witness list names every required order-64 quotient root. -/
theorem order64_rank_four_root_isom_source_cover (i : Fin 90) (k : Nat)
    (hi : order64ChartRank i = 4) (hk : k ∈ (order64OrbitChart i).nonsplitRoots) :
    ∃ r : Fin order64RankFourRootIsomData.size,
      (order128Certificate (order64RankFourRootIsomData[r.val]).1).parentIndex = i ∧
      (order128Certificate (order64RankFourRootIsomData[r.val]).1).parentRoot = k :=
  order64_root_isom_source_cover _ order64RankFourRootSourceIndices i k hi hk

end Erdos1160

/-- info: 'Erdos1160.order64_rank_three_root_isom_source_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order64_rank_three_root_isom_source_cover

/-- info: 'Erdos1160.order64_rank_four_root_isom_source_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order64_rank_four_root_isom_source_cover
