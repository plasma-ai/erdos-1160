module

public import Erdos1160.Order512RankThreeVerifiedCount
public import Erdos1160.OrderFiveHundredTwelveRankTwo
import Erdos1160.DihedralBinaryKernelCount
import Erdos1160.RankKernelCount
import all Erdos1160.Order512RankThreeCertificateCount
import all Erdos1160.OrderFiveHundredTwelveRankTwo

/-!
# Lower and higher generator ranks at order 1024

The rank-two and rank-three counts use the checked marked parents at
orders thirty-two and sixty-four. The highest ranks use the relation
kernel estimate with at most one extension step.
-/

@[expose] public section

open CategoryTheory Finset Subgroup

namespace Erdos1160

private def order1024RankTwoParentWeight (i : Fin 90) : ℕ :=
  2 ^ (5 * (order64CocycleChart i).basis.length + 20)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem order1024RankTwoParentWeight_sum :
    ∑ i : RankTwoParent, order1024RankTwoParentWeight i.val = 113975547133952 := by
  rw [← Finset.sum_subtype (Finset.univ.filter (fun i : Fin 90 => order64ChartRank i = 2))
    (fun _ => by simp) order1024RankTwoParentWeight]
  decide +kernel

/-- At most 113,975,547,133,952 groups of order 1024 have generator rank two. -/
theorem order1024_rank_two_classes_le :
    gWith (fun G : FiniteGrp.{0} => Group.rank G = 2) 1024 ≤ 113975547133952 := by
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
  have h := fixed_rank_groups_le_weighted_root_sum (a := 5) (t := 5)
    (by decide : 2 ≤ 5) Q hQ hQr J hJ q hq μ hμ hcover
  change gWith (fun G : FiniteGrp.{0} => Group.rank G = 2) 1024 ≤
    ∑ i : RankTwoParent, order1024RankTwoParentWeight i.val at h
  exact h.trans_eq order1024RankTwoParentWeight_sum


set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
/-- The order-1024 rank-three count uses four central steps from the
checked order-sixty-four representatives. -/
theorem order1024_rank_three_le :
    gWith (fun G : FiniteGrp.{0} => Group.rank G = 3) 1024 ≤ 22467180083806208 := by
  classical
  have hmaps := order64RankThreeRootIsochecked_or_same
  have hpivots := rankThree64PivotCertificates_checked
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
  have hcount := fixed_rank_groups_le_weighted_root_sum (a := 6) (t := 4) (d := 3)
    (by decide) RepGroup hcard hr J hJ q hq μ hμ (rank_three_representatives_cover hmaps)
  calc
    _ ≤ ∑ j : ValidRankedRep, 2 ^ (4 * (rankThree64Representative j.val).freeCount + 18) := hcount
    _ = ∑ j ∈ (univ : Finset (Fin 137)).filter (fun j =>
        ∃ h : IsCentralTwoCocycle (RepCocycle j), Group.rank (centralTwoModel (RepCocycle j) h) = 3),
        2 ^ (4 * (rankThree64Representative j).freeCount + 18) := by
      exact (sum_subtype (p := fun j =>
        ∃ h : IsCentralTwoCocycle (RepCocycle j), Group.rank (centralTwoModel (RepCocycle j) h) = 3)
        (univ.filter fun j => ∃ h : IsCentralTwoCocycle (RepCocycle j),
          Group.rank (centralTwoModel (RepCocycle j) h) = 3)
        (fun _ => by simp) (fun j => 2 ^ (4 * (rankThree64Representative j).freeCount + 18))).symm
    _ ≤ ∑ j : Fin 137, 2 ^ (4 * (rankThree64Representative j).freeCount + 18) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    _ = _ := by decide +kernel


private theorem order1024_low_rank_isCyclic (P : FiniteGrp.{0}) (hcard : Nat.card P = 1024)
    (hrank : Group.rank P ≤ 1) : IsCyclic P := by
  let : Nontrivial P := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have hpos := Group.rank_pos (G := P)
  obtain ⟨S, hS, hgen⟩ := Group.rank_spec P
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (show S.card = 1 by omega)
  exact isCyclic_iff_exists_zpowers_eq_top.mpr ⟨x, by simpa [zpowers_eq_closure] using hgen⟩

private theorem order1024_low_rank_count_le :
    gWith (fun P => Group.rank P ≤ 1) 1024 ≤ 1 := by
  let C := FiniteGrp.of (Multiplicative (ZMod 1024))
  have hc : Nat.card C = 1024 := by
    change Nat.card (Multiplicative (ZMod 1024)) = 1024
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hcover : classesWith (fun P => Group.rank P ≤ 1) 1024 ⊆ {cls C} := by
    rintro _ ⟨P, ⟨hp, hr⟩, rfl⟩
    let : IsCyclic P := order1024_low_rank_isCyclic P hp hr
    let : IsCyclic C := inferInstanceAs (IsCyclic (Multiplicative (ZMod 1024)))
    exact Set.mem_singleton_iff.mpr ((cls_eq_iff _ _).2 ⟨mulEquivOfCyclicCardEq (hp.trans hc.symm)⟩)
  change (classesWith (fun P => Group.rank P ≤ 1) 1024).ncard ≤ 1
  simpa using Set.ncard_le_ncard hcover (Set.finite_singleton (cls C))

/-- The classes at generator ranks outside four through eight contribute
at most 22,721,893,119,295,490 groups of order 1024. -/
theorem order1024_outer_rank_classes_le :
    gWith (fun G => Group.rank G ≤ 3 ∨ 9 ≤ Group.rank G) 1024 ≤ 22721893119295490 := by
  let P : Fin 5 → FiniteGrp.{0} → Prop := ![fun G => Group.rank G ≤ 1,
    fun G => Group.rank G = 2, fun G => Group.rank G = 3,
    fun G => Group.rank G = 9, fun G => Group.rank G = 10]
  have h := Higman.gWith_le_sum_of_order_cover P (n := 1024)
    (P := fun G => Group.rank G ≤ 3 ∨ 9 ≤ Group.rank G) (by
      intro G hG hr
      have hR := rank_le_of_card_two_pow G (a := 10) hG
      rcases hr with h | h
      · by_cases hl : Group.rank G ≤ 1
        · exact ⟨0, hl⟩
        by_cases hm : Group.rank G = 2
        · exact ⟨1, hm⟩
        · exact ⟨2, show Group.rank G = 3 by omega⟩
      · by_cases hl : Group.rank G = 9
        · exact ⟨3, hl⟩
        · exact ⟨4, show Group.rank G = 10 by omega⟩)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
  have h₉ : gWith (P 3) 1024 ≤ 140737488355328 :=
    (rank_two_group_classes_le 9 1).trans_eq (by decide +kernel)
  have h₁₀ : gWith (P 4) 1024 ≤ 1 :=
    (rank_two_group_classes_le 10 0).trans_eq (by decide +kernel)
  exact h.trans ((Nat.add_le_add order1024_low_rank_count_le (Nat.add_le_add order1024_rank_two_classes_le
    (Nat.add_le_add order1024_rank_three_le (Nat.add_le_add h₉ h₁₀)))).trans_eq (by decide))

end Erdos1160

/-- info: 'Erdos1160.order1024_rank_two_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1024_rank_two_classes_le

/-- info: 'Erdos1160.order1024_rank_three_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1024_rank_three_le

/-- info: 'Erdos1160.order1024_outer_rank_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1024_outer_rank_classes_le
