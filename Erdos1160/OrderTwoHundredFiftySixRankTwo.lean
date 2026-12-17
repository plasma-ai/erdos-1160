module

public import Erdos1160.OrderThirtyTwoRelationLayers
public import Erdos1160.RankWeightedRootAggregation

/-!
# Two-generator groups of order 256

Each group descends through three central Frattini quotients to a checked
marked parent of order thirty-two. The parent relation dimensions give
the weights of the descendant counts.
-/

@[expose] public section

open CategoryTheory Finset

namespace Erdos1160

private abbrev RankTwoParent := {i : Fin 90 // order64ChartRank i = 2}

private def rankTwoParentWeight (i : Fin 90) : ℕ :=
  2 ^ (3 * (order64CocycleChart i).basis.length + 6)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem rankTwoParentWeight_sum :
    ∑ i : RankTwoParent, rankTwoParentWeight i.val = 8830976 := by
  rw [← Finset.sum_subtype (Finset.univ.filter (fun i : Fin 90 => order64ChartRank i = 2))
    (fun _ => by simp) rankTwoParentWeight]
  decide +kernel

/-- At most 8,830,976 groups of order 256 have generator rank two. -/
theorem order256_rank_two_classes_le :
    gWith (fun G : FiniteGrp.{0} => Group.rank G = 2) 256 ≤ 8830976 := by
  let Q (i : RankTwoParent) := FiniteGrp.of (OrderSixtyFourParent i.val)
  let J (i : RankTwoParent) := OrderSixtyFourGenerators i.val
  let q (i : RankTwoParent) : FreeGroup (J i) →* Q i :=
    FreeGroup.lift (order64GeneratorWords i.val).generator
  let μ (i : RankTwoParent) := (order64CocycleChart i.val).basis.length
  have hQ (i : RankTwoParent) : Nat.card (Q i) = 2 ^ 5 :=
    (Nat.card_congr (order64ParentEquiv i.val)).trans (Nat.card_fin 32)
  have hQr (i : RankTwoParent) : Group.rank (Q i) = 2 :=
    (orderThirtyTwoRankModel_rank (order64ParentIndex i.val)).trans i.property
  have hJ (i : RankTwoParent) : Nat.card (J i) = 2 := by
    change Nat.card (Fin (order64ChartRank i.val)) = 2
    rw [Nat.card_fin, i.property]
  have hq (i : RankTwoParent) : Function.Surjective (q i) := by
    let w := order64GeneratorWords i.val
    intro x
    refine ⟨((w.word x).map FreeGroup.of).prod, ?_⟩
    have hgen : (q i : FreeGroup (J i) → Q i) ∘ FreeGroup.of = w.generator :=
      funext fun _ => FreeGroup.lift_apply_of
    rw [map_list_prod, List.map_map, hgen]
    exact w.prod_word (show OrderSixtyFourParent i.val from x)
  have hμ (i : RankTwoParent) :
      Module.finrank (ZMod 2) (ExponentTwoLayerSpace (q i).ker) ≤ μ i :=
    order64_marked_parent_relation_layer_le i.val
  have hcover (G : FiniteGrp.{0}) (hG : Nat.card G = 2 ^ 5) (hr : Group.rank G = 2) :
      ∃ i : RankTwoParent, Nonempty (G ≃* Q i) := by
    obtain ⟨i, hi, e⟩ := order_thirty_two_rank_two_parent_cover G hG hr
    exact ⟨⟨i, hi⟩, e⟩
  have h := fixed_rank_groups_le_weighted_root_sum (a := 5) (t := 3)
    (by decide : 2 ≤ 5) Q hQ hQr J hJ q hq μ hμ hcover
  change gWith (fun G : FiniteGrp.{0} => Group.rank G = 2) 256 ≤
    ∑ i : RankTwoParent, rankTwoParentWeight i.val at h
  exact h.trans_eq rankTwoParentWeight_sum

end Erdos1160

/-- info: 'Erdos1160.order256_rank_two_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order256_rank_two_classes_le
