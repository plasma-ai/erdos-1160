module

public import Erdos1160.Order512RankThreeCertificateCount

import all Erdos1160.Order512RankThreeCertificateCount

/-!
# Rank-three groups of order 256 from the order-64 representatives

Two central steps use the same checked representative charts as the
order-512 comparison.
-/

@[expose] public section

namespace Erdos1160

open Finset

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
/-- The representative sum with two steps of rank-three growth. -/
theorem order64_rank_three_representative_two_step_weight_sum :
    ∑ j : Fin 137, 2 ^ (2 * (rankThree64Representative j).freeCount + 3) = 7327744 := by
  decide +kernel

/-- The order-256 rank-three count from the checked order-64 representatives. -/
theorem order256_rank_three_le_of_root_certificates
    (hmaps : RankThree64MapCertificatesChecked) (hpivots : RankThree64PivotCertificatesChecked) :
    gWith (fun G : FiniteGrp.{0} => Group.rank G = 3) 256 ≤ 7327744 := by
  classical
  let J (j : ValidRankedRep) := Fin (rankThree64Representative j.val).rank
  let w := rankThreeWords hpivots
  let q (j : ValidRankedRep) : FreeGroup (J j) →* RepGroup j := FreeGroup.lift (w j).generator
  have hq (j : ValidRankedRep) : Function.Surjective (q j) := by
    intro x
    refine ⟨(((w j).word x).map FreeGroup.of).prod, ?_⟩
    rw [map_list_prod, List.map_map]
    change (((w j).word x).map (fun i => q j (FreeGroup.of i))).prod = x
    simpa only [q, FreeGroup.lift_apply_of] using (w j).prod_word x
  have hcard (j : ValidRankedRep) : Nat.card (RepGroup j) = 2 ^ 6 := by
    change Nat.card (OrderSixtyFourParent (rankThree64Representative j.val).parentIndex × ZMod 2) = 2 ^ 6
    rw [Nat.card_prod, Nat.card_congr (order64ParentEquiv _), Nat.card_fin, Nat.card_zmod]
    decide
  have hr (j : ValidRankedRep) : Group.rank (RepGroup j) = 3 := j.property.choose_spec
  have hJ (j : ValidRankedRep) : Nat.card (J j) = 3 := by
    rw [Nat.card_fin]
    exact rank_three_representative_mark_count j.val
  let μ (j : ValidRankedRep) := (rankThree64Representative j.val).freeCount
  have hμ (j : ValidRankedRep) : Module.finrank (ZMod 2) (ExponentTwoLayerSpace (q j).ker) ≤ μ j :=
    marked_relation_layer_finrank_le_of_cocycle_card (w j)
      (Order128RootChart.normalized_cocycle_card_le_of_prefix_products _ _
        (hpivots j.val) j.property.choose).choose_spec
  have hcount := fixed_rank_groups_le_weighted_root_sum (a := 6) (t := 2) (d := 3)
    (by decide) RepGroup hcard hr J hJ q hq μ hμ (rank_three_representatives_cover hmaps)
  calc
    _ ≤ ∑ j : ValidRankedRep, 2 ^ (2 * (rankThree64Representative j.val).freeCount + 3) := hcount
    _ = ∑ j ∈ (univ : Finset (Fin 137)).filter (fun j =>
        ∃ h : IsCentralTwoCocycle (RepCocycle j), Group.rank (centralTwoModel (RepCocycle j) h) = 3),
        2 ^ (2 * (rankThree64Representative j).freeCount + 3) := by
      exact (sum_subtype (p := fun j =>
        ∃ h : IsCentralTwoCocycle (RepCocycle j), Group.rank (centralTwoModel (RepCocycle j) h) = 3)
        (univ.filter fun j => ∃ h : IsCentralTwoCocycle (RepCocycle j),
          Group.rank (centralTwoModel (RepCocycle j) h) = 3)
        (fun _ => by simp) (fun j => 2 ^ (2 * (rankThree64Representative j).freeCount + 3))).symm
    _ ≤ ∑ j : Fin 137, 2 ^ (2 * (rankThree64Representative j).freeCount + 3) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    _ = _ := order64_rank_three_representative_two_step_weight_sum


end Erdos1160

/-- info: 'Erdos1160.order256_rank_three_le_of_root_certificates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order256_rank_three_le_of_root_certificates
