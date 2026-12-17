module

public import Erdos1160.OrderOneHundredTwentyEightMappedRootCount
import all Erdos1160.OrderOneHundredTwentyEightMappedRootCount
import all Erdos1160.OrderOneHundredTwentyEightMiddleRankCount

/-!
# Independent order-128 rank caps

The original rank-two charts and the mapped rank-three and rank-four
charts can be checked separately.
-/

@[expose] public section

namespace Erdos1160

/-- The original rank-two charts give the rank-two cap. -/
theorem g_one_hundred_twenty_eight_rank_two_cap_of_certificates
    (h2 : ∀ j : Fin 1060,
      order64ChartRank (order128Certificate j).parentIndex = 2 → (order128Certificate j).Checked) :
    gWith (fun G : FiniteGrp.{0} => Group.rank G = 2) 128 ≤ 2816 := by
  have h := g_one_hundred_twenty_eight_rank_le_sum_certificate_counts (d := 2) (by decide)
    (fun j : RankedRoot 2 => (order128Certificate j.val).parentIndex)
    (fun j => (order128Certificate j.val).parentRoot)
    (fun j => 2 ^ (order128Certificate j.val).freeCount)
    rank_root_cover
    (fun j hf => (order128Certificate j.val).extension_count_le_of_prefix_products
      (order128Certificate j.val).rightProducts (h2 j.val j.property) hf)
  exact h.trans_eq middle_rank_sums.1

/-- The mapped rank-three and rank-four caps require only their own representative charts. -/
theorem g_one_hundred_twenty_eight_rank_three_four_caps_of_mapped_certificates
    (hsource3 : Order128MappedRootSourceCover 3 order64RankThreeRootIsomData)
    (hmap3 : Order128RootMapsChecked order128RankThreeRepresentative
      order64RankThreeRootIsomData order64RankThreeRootInverseData)
    (hcap3 : ∀ j, (order128RankThreeRepresentative j).Checked)
    (hsource4 : Order128MappedRootSourceCover 4 order64RankFourRootIsomData)
    (hmap4 : Order128RootMapsChecked order128RankFourRepresentative
      order64RankFourRootIsomData order64RankFourRootInverseData)
    (hcap4 : ∀ j, (order128RankFourRepresentative j).Checked) :
    gWith (fun G : FiniteGrp.{0} => Group.rank G = 3) 128 ≤ 7968 ∧
      gWith (fun G : FiniteGrp.{0} => Group.rank G = 4) 128 ≤ 35584 := by
  have h3 := g_one_hundred_twenty_eight_rank_le_sum_mapped_root_counts (by decide : 3 ≤ 4)
    _ _ _ hsource3 hmap3 hcap3
  have h4 := g_one_hundred_twenty_eight_rank_le_sum_mapped_root_counts (by decide : 4 ≤ 4)
    _ _ _ hsource4 hmap4 hcap4
  exact ⟨h3.trans_eq mapped_representative_weight_sums.1, h4.trans_eq mapped_representative_weight_sums.2⟩

end Erdos1160

/-- info: 'Erdos1160.g_one_hundred_twenty_eight_rank_two_cap_of_certificates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_one_hundred_twenty_eight_rank_two_cap_of_certificates

/-- info: 'Erdos1160.g_one_hundred_twenty_eight_rank_three_four_caps_of_mapped_certificates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_one_hundred_twenty_eight_rank_three_four_caps_of_mapped_certificates
