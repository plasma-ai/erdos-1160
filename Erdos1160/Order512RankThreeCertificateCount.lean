module

public import Erdos1160.MarkedRelationLayerCocycles
public import Erdos1160.OrderOneHundredTwentyEightCertificateChecks
public import Erdos1160.OrderOneHundredTwentyEightQuotients
public import Erdos1160.OrderSixtyFourRankThreeRootIsoCheckCommon
public import Erdos1160.OrderSixtyFourRootCocycleCard
public import Erdos1160.OrderSixtyFourRootIsoCheck
public import Erdos1160.OrderSixtyFourRootIsomCoverage
public import Erdos1160.OrderSixtyFourRootRepresentativeWeights
public import Erdos1160.RankWeightedRootAggregation

/-!
# Rank-three groups of order 512 from the order-64 representatives

The isomorphism witnesses cover all rank-three quotient roots, while
the pivot certificates bound only the normalized factor sets on their
representatives. Three central index-two steps give the resulting count.
-/

@[expose] public section

namespace Erdos1160

open Finset

/-- The order-128 cocycle chart of an order-64 representative. -/
def rankThree64Representative (j : Fin 137) : Order128RootChart :=
  order128Certificate order64RankThreeRepresentativeIndices[j.val]!

/-- Every root is its own representative or passes its saved right-product checks. -/
def RankThree64MapCertificatesChecked : Prop :=
  ∀ i : Fin 717, order64RankThreeRootIsoSource i = order64RankThreeRootIsoTarget i ∨
    order64RankThreeRootIsoChecked i

/-- Each representative's pivot rows certify its normalized cocycle bound. -/
def RankThree64PivotCertificatesChecked : Prop :=
  ∀ i : Fin 137, (rankThree64Representative i).Checked

private abbrev RepCocycle (j : Fin 137) :=
  order64DecodedCocycle (rankThree64Representative j).parentIndex (rankThree64Representative j).parentRoot

private abbrev ValidRankedRep :=
  {j : Fin 137 // ∃ h : IsCentralTwoCocycle (RepCocycle j),
    Group.rank (centralTwoModel (RepCocycle j) h) = 3}

private noncomputable def RepGroup (j : ValidRankedRep) : FiniteGrp.{0} :=
  FiniteGrp.of (centralTwoModel (RepCocycle j.val) j.property.choose)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem rank_three_representative_mark_count (j : Fin 137) :
    (rankThree64Representative j).rank = 3 := by
  revert j
  decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 16000 in
private theorem rank_three_representatives_cover
    (hmaps : RankThree64MapCertificatesChecked) :
    ∀ (G : FiniteGrp.{0}), Nat.card G = 64 → Group.rank G = 3 →
      ∃ j : ValidRankedRep, Nonempty (G ≃* RepGroup j) := by
  intro G hG hr
  obtain ⟨i, k, hi, hk, hvalid, ⟨e⟩⟩ :=
    order_sixty_four_nonsplit_root_model hG (hr.trans_le (by decide : 3 ≤ 4))
  obtain ⟨r, hparent, hroot⟩ := order64_rank_three_root_isom_source_cover i k (hi.trans hr) hk
  let p := order64RankThreeRootIsomData[r.val]
  let E (a : Fin 90) (b : ℕ) := ∃ h : IsCentralTwoCocycle (order64DecodedCocycle a b),
    Nonempty (G ≃* centralTwoModel (order64DecodedCocycle a b) h)
  have hE : E (order128Certificate p.1).parentIndex (order128Certificate p.1).parentRoot := by
    change E (order128Certificate order64RankThreeRootIsomData[r.val].1).parentIndex
      (order128Certificate order64RankThreeRootIsomData[r.val].1).parentRoot
    rw [hparent, hroot]
    exact ⟨hvalid, ⟨e.symm⟩⟩
  have hsize : order64RankThreeRootIsomData.size = 717 := by decide +kernel
  let r' : Fin 717 := Fin.cast hsize r
  have hentry : order64RankThreeRootIsomData[r'.val]! = p := by
    change order64RankThreeRootIsomData[r.val]! = order64RankThreeRootIsomData[r.val]
    exact getElem!_pos order64RankThreeRootIsomData r.val r.isLt
  have hrow : p.1 = order64RankThreeRepresentativeIndices[p.2.1.val]! ∨
      (order128Certificate p.1).RootIsoCheck (rankThree64Representative p.2.1)
        p.2.2 order64RankThreeRootInverseData[r'.val]! := by
    simpa only [order64RankThreeRootIsoChecked, order64RankThreeRootIsoSource,
      order64RankThreeRootIsoTarget, rankThree64Representative, hentry] using hmaps r'
  have ht : E (rankThree64Representative p.2.1).parentIndex
      (rankThree64Representative p.2.1).parentRoot := by
    rcases hrow with heq | hcheck
    · unfold rankThree64Representative
      rw [← heq]
      exact hE
    · obtain ⟨hs, ⟨es⟩⟩ := hE
      obtain ⟨ht, ⟨et⟩⟩ := Order128RootChart.root_iso_of_check _ _ _ _ hcheck hs
      exact ⟨ht, ⟨es.trans et⟩⟩
  obtain ⟨ht, ⟨et⟩⟩ := ht
  let j : ValidRankedRep := ⟨p.2.1, ht, (Group.rank_congr et).symm.trans hr⟩
  exact ⟨j, ⟨et⟩⟩

private noncomputable def rankThreeWords (hpivots : RankThree64PivotCertificatesChecked)
    (j : ValidRankedRep) :
    CentralTwoGeneratorWords (RepGroup j) (Fin (rankThree64Representative j.val).rank) :=
  (Order128RootChart.normalized_cocycle_card_le_of_prefix_products _ _
    (hpivots j.val) j.property.choose).choose

/-- The order-512 rank-three count from the checked root isomorphisms and
the pivot certificates on the representatives. -/
theorem order512_rank_three_le_of_root_certificates
    (hmaps : RankThree64MapCertificatesChecked) (hpivots : RankThree64PivotCertificatesChecked) :
    gWith (fun G : FiniteGrp.{0} => Group.rank G = 3) 512 ≤ 114894569472 := by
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
  have hcount := fixed_rank_groups_le_weighted_root_sum (a := 6) (t := 3) (d := 3)
    (by decide) RepGroup hcard hr J hJ q hq μ hμ (rank_three_representatives_cover hmaps)
  calc
    _ ≤ ∑ j : ValidRankedRep, 2 ^ (3 * (rankThree64Representative j.val).freeCount + 9) := hcount
    _ = ∑ j ∈ (univ : Finset (Fin 137)).filter (fun j =>
        ∃ h : IsCentralTwoCocycle (RepCocycle j), Group.rank (centralTwoModel (RepCocycle j) h) = 3),
        2 ^ (3 * (rankThree64Representative j).freeCount + 9) := by
      exact (sum_subtype (p := fun j =>
        ∃ h : IsCentralTwoCocycle (RepCocycle j), Group.rank (centralTwoModel (RepCocycle j) h) = 3)
        (univ.filter fun j => ∃ h : IsCentralTwoCocycle (RepCocycle j),
          Group.rank (centralTwoModel (RepCocycle j) h) = 3)
        (fun _ => by simp) (fun j => 2 ^ (3 * (rankThree64Representative j).freeCount + 9))).symm
    _ ≤ ∑ j : Fin 137, 2 ^ (3 * (rankThree64Representative j).freeCount + 9) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    _ = _ := order64_rank_three_representative_weight_sum

end Erdos1160

/-- info: 'Erdos1160.order512_rank_three_le_of_root_certificates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order512_rank_three_le_of_root_certificates
