module

public import Erdos1160.RankFourGrowthConsumer
public import Erdos1160.Order512RankFourMixedCertificateCount
public import Erdos1160.RankFourGrowthData
public import Erdos1160.RankFourFrattiniSquareWords

import all Erdos1160.Order512RankFourMixedCertificateCount
import all Erdos1160.RankWeightedRootAggregation

/-!
# Rank-four groups of order 512 from projected cocycle weights

The certified order-64 representatives cover all marked quotient roots.
Each first child contributes the weighted bound for its final two steps.
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- The projected forms need checking only on the sixty-eight representatives. -/
def RankFour64GrowthCertificatesChecked : Prop :=
  ∀ (j : Fin 68) (hr : (rankFour64Representative j).rank = 4),
    (rankFourGrowthData j).Checked (rankFour64Representative j) hr (rankFourFrattiniSquareWords j)

/-- The weighted first extensions count all rank-four order-512 groups. -/
theorem order512_rank_four_le_projected_sum
    (hpivots : RankFour64PivotCertificatesChecked)
    (hgrowth : RankFour64GrowthCertificatesChecked) :
    gWith (fun G : FiniteGrp.{0} => Group.rank G = 4) 512 ≤
      ∑ j : Fin 68, (rankFourGrowthData j).totalWeight := by
  classical
  let w (j : ValidRankedRep) : CentralTwoGeneratorWords (RepGroup j) (Fin 4) :=
    (rankFour64Representative j.val).rankFourCheckedWords
      (hpivots j.val) (rank_four_representative_mark_count j.val) j.property.choose
  let q (j : ValidRankedRep) : FreeGroup (Fin 4) →* RepGroup j := FreeGroup.lift (w j).generator
  have hq (j : ValidRankedRep) : Function.Surjective (q j) := by
    intro x
    refine ⟨(((w j).word x).map FreeGroup.of).prod, ?_⟩
    have hgen : (q j : FreeGroup (Fin 4) → RepGroup j) ∘ FreeGroup.of = (w j).generator :=
      funext fun _ => FreeGroup.lift_apply_of
    rw [map_list_prod, List.map_map, hgen, (w j).prod_word]
  have hcard (j : ValidRankedRep) : Nat.card (RepGroup j) = 2 ^ 6 := by
    change Nat.card (OrderSixtyFourParent (rankFour64Representative j.val).parentIndex × ZMod 2) = 2 ^ 6
    rw [Nat.card_prod, Nat.card_congr (order64ParentEquiv _), Nat.card_fin, Nat.card_zmod]
    decide
  have hr (j : ValidRankedRep) : Group.rank (RepGroup j) = 4 := j.property.choose_spec
  have hJ (_ : ValidRankedRep) : Nat.card (Fin 4) = 4 := Nat.card_fin _
  have hcover := rank_four_representatives_cover order64RankFourRootIsochecked_or_same
  have hclasses := order512_rank_four_le_weighted_first_children RepGroup hcard hr
    (fun _ => Fin 4) hJ q hq hcover
  refine hclasses.trans ?_
  calc
    _ ≤ ∑ j : ValidRankedRep, (rankFourGrowthData j.val).totalWeight := by
      apply sum_le_sum
      intro j _
      have hPhi := free_ker_le_exponentTwoLayer_of_rank (a := 6) (hJ j) (RepGroup j)
        (hcard j) (hr j) (q j) (hq j)
      have hk : IsPGroup 2 (RepGroup j) := IsPGroup.of_card (hcard j)
      exact (rankFour64Representative j.val).rank_four_first_children_le_certificate_weight
        (hpivots j.val) (rank_four_representative_mark_count j.val) j.property.choose hk hPhi
        (rankFourGrowthData j.val) (hgrowth j.val (rank_four_representative_mark_count j.val))
    _ = ∑ j ∈ (univ : Finset ValidRankedRep).image Subtype.val, (rankFourGrowthData j).totalWeight :=
      (sum_image (s := (univ : Finset ValidRankedRep))
        (f := fun j => (rankFourGrowthData j).totalWeight) Subtype.val_injective.injOn).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _

end Erdos1160

/-- info: 'Erdos1160.order512_rank_four_le_projected_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order512_rank_four_le_projected_sum
