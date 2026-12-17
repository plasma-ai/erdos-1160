module

public import Erdos1160.Order512RankFourMixedCertificateCount
public import Erdos1160.RankWeightedRootAggregation
import all Erdos1160.Order512RankFourMixedCertificateCount

/-!
# Rank-four groups of order 256

The same marked order-64 root cover counts order-256 groups in two
central descents.
-/

@[expose] public section

open Finset

namespace Erdos1160

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem rank_four_representative_order256_weights :
    ∑ j : Fin 68, 2 ^ (2 * (rankFour64Representative j).freeCount + 4) = 433061888 := by
  decide +kernel

/-- The verified rank-four quotient cover and representative pivot checks
bound the order-256 kernel count. -/
theorem order256_rank_four_le_of_root_certificates
    (hpivots : RankFour64PivotCertificatesChecked) :
    gWith (fun G : FiniteGrp.{0} => Group.rank G = 4) 256 ≤ 433061888 := by
  classical
  let J (j : ValidRankedRep) := Fin (rankFour64Representative j.val).rank
  let w := rankFourWords hpivots
  let q (j : ValidRankedRep) : FreeGroup (J j) →* RepGroup j := FreeGroup.lift (w j).generator
  have hq (j : ValidRankedRep) : Function.Surjective (q j) := by
    intro x
    refine ⟨(((w j).word x).map FreeGroup.of).prod, ?_⟩
    rw [map_list_prod, List.map_map]
    change (((w j).word x).map (fun i => q j (FreeGroup.of i))).prod = x
    simpa only [q, FreeGroup.lift_apply_of] using (w j).prod_word x
  have hcard (j : ValidRankedRep) : Nat.card (RepGroup j) = 2 ^ 6 := by
    change Nat.card (OrderSixtyFourParent (rankFour64Representative j.val).parentIndex × ZMod 2) = 2 ^ 6
    rw [Nat.card_prod, Nat.card_congr (order64ParentEquiv _), Nat.card_fin, Nat.card_zmod]
    decide
  have hr (j : ValidRankedRep) : Group.rank (RepGroup j) = 4 := j.property.choose_spec
  have hJ (j : ValidRankedRep) : Nat.card (J j) = 4 := by
    rw [Nat.card_fin]
    exact rank_four_representative_mark_count j.val
  let μ (j : ValidRankedRep) := (rankFour64Representative j.val).freeCount
  have hμ (j : ValidRankedRep) : Module.finrank (ZMod 2) (ExponentTwoLayerSpace (q j).ker) ≤ μ j :=
    marked_relation_layer_finrank_le_of_cocycle_card (w j)
      (Order128RootChart.normalized_cocycle_card_le_of_prefix_products _ _
        (hpivots j.val) j.property.choose).choose_spec
  have hcount := fixed_rank_groups_le_weighted_root_sum (a := 6) (t := 2) (d := 4)
    (by decide) RepGroup hcard hr J hJ q hq μ hμ
    (rank_four_representatives_cover order64RankFourRootIsochecked_or_same)
  calc
    _ ≤ ∑ j : ValidRankedRep, 2 ^ (2 * (rankFour64Representative j.val).freeCount + 4) := hcount
    _ = ∑ j ∈ (univ : Finset (Fin 68)).filter (fun j =>
        ∃ h : IsCentralTwoCocycle (RepCocycle j), Group.rank (centralTwoModel (RepCocycle j) h) = 4),
        2 ^ (2 * (rankFour64Representative j).freeCount + 4) := by
      exact (sum_subtype (p := fun j =>
        ∃ h : IsCentralTwoCocycle (RepCocycle j), Group.rank (centralTwoModel (RepCocycle j) h) = 4)
        (univ.filter fun j => ∃ h : IsCentralTwoCocycle (RepCocycle j),
          Group.rank (centralTwoModel (RepCocycle j) h) = 4)
        (fun _ => by simp) (fun j => 2 ^ (2 * (rankFour64Representative j).freeCount + 4))).symm
    _ ≤ ∑ j : Fin 68, 2 ^ (2 * (rankFour64Representative j).freeCount + 4) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    _ = _ := rank_four_representative_order256_weights

end Erdos1160

/-- info: 'Erdos1160.order256_rank_four_le_of_root_certificates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order256_rank_four_le_of_root_certificates
