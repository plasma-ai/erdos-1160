module

public import Erdos1160.MarkedRelationLayerCocycles
public import Erdos1160.OrderSixtyFourColumnCompleteness
import all Erdos1160.OrderSixtyFourLowRankCover

/-!
# Relation-layer bounds from the order-thirty-two charts

The checked normalized cocycle basis bounds the relation layer of each
marked order-thirty-two parent.
-/

@[expose] public section

namespace Erdos1160

/-- The rank bound for the free presentation given by the checked quotient
words of an order-sixty-four extension chart. -/
theorem order64_marked_parent_relation_layer_le (i : Fin 90) :
    Module.finrank (ZMod 2)
      (ExponentTwoLayerSpace (FreeGroup.lift (order64GeneratorWords i).generator).ker) ≤
        (order64CocycleChart i).basis.length := by
  classical
  apply marked_relation_layer_finrank_le_of_cocycle_card
  let C := {c : OrderSixtyFourParent i → OrderSixtyFourParent i → ZMod 2 //
    IsCentralTwoCocycle c ∧ (order64GeneratorWords i).ColumnsNormalized c}
  let code (c : C) : Fin (2 ^ (order64CocycleChart i).basis.length) :=
    (order64CocycleComplete i c.property.1 c.property.2).choose
  have hinj : Function.Injective code := by
    intro c d h
    apply Subtype.ext
    exact (order64CocycleComplete i c.property.1 c.property.2).choose_spec.trans
      ((congrArg (fun k : Fin (2 ^ (order64CocycleChart i).basis.length) =>
        order64DecodedCocycle i k.val) h).trans
        (order64CocycleComplete i d.property.1 d.property.2).choose_spec.symm)
  exact (Nat.card_le_card_of_injective code hinj).trans_eq (Nat.card_fin _)

/-- The checked parent rows cover every two-generator group of order
thirty-two. -/
theorem order_thirty_two_rank_two_parent_cover (G : Type) [Group G] [Finite G]
    (hG : Nat.card G = 32) (hr : Group.rank G = 2) :
    ∃ i : Fin 90, order64ChartRank i = 2 ∧ Nonempty (G ≃* OrderSixtyFourParent i) := by
  obtain ⟨j, hj, helig, ⟨u⟩⟩ := order_thirty_two_low_rank_chart_cover G hG (by omega)
  obtain ⟨i, hi⟩ := order64_parent_rows_cover j helig
  refine ⟨i, ?_, ⟨?_⟩⟩
  · rw [order64ChartRank, hi, hj, hr]
  · change G ≃* OrderThirtyTwoRankModel (order64ParentIndex i)
    rw [hi]
    exact u

end Erdos1160

/-- info: 'Erdos1160.order64_marked_parent_relation_layer_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order64_marked_parent_relation_layer_le

/-- info: 'Erdos1160.order_thirty_two_rank_two_parent_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order_thirty_two_rank_two_parent_cover
