module

public import Erdos1160.MarkedRelationLayerCocycles
public import Erdos1160.OrderOneHundredTwentyEightCertificateChecks
public import Erdos1160.OrderOneHundredTwentyEightQuotients
public import Erdos1160.OrderSixtyFourRankFourRootIsoCheckComplete
public import Erdos1160.OrderSixtyFourRootCocycleCard
public import Erdos1160.OrderSixtyFourRootIsoCheck
public import Erdos1160.OrderSixtyFourRootIsomCoverage
public import Erdos1160.OrderSixtyFourRootRepresentativeWeights
public import Erdos1160.Order512RankFourMixedDescent
import all Erdos1160.RankWeightedRootAggregation

/-!
# Rank-four mixed central descents from verified order-64 representatives

The checked isomorphism witnesses reduce the order-64 root cover to
sixty-eight representatives. The mixed central descent bound needs only
the normalized cocycle counts for those representatives.
-/

@[expose] public section

namespace Erdos1160

open Finset

/-- The order-128 cocycle chart of an order-64 representative. -/
def rankFour64Representative (j : Fin 68) : Order128RootChart :=
  order128Certificate order64RankFourRepresentativeIndices[j.val]!

/-- Every root is its own representative or passes its saved right-product checks. -/
def RankFour64MapCertificatesChecked : Prop :=
  ∀ i : Fin 137, order64RankFourRootIsoSource i = order64RankFourRootIsoTarget i ∨
    order64RankFourRootIsoChecked i

/-- Each representative's pivot rows certify its normalized cocycle bound. -/
def RankFour64PivotCertificatesChecked : Prop :=
  ∀ i : Fin 68, (rankFour64Representative i).Checked

private abbrev RepCocycle (j : Fin 68) :=
  order64DecodedCocycle (rankFour64Representative j).parentIndex (rankFour64Representative j).parentRoot

private abbrev ValidRankedRep :=
  {j : Fin 68 // ∃ h : IsCentralTwoCocycle (RepCocycle j),
    Group.rank (centralTwoModel (RepCocycle j) h) = 4}

private noncomputable def RepGroup (j : ValidRankedRep) : FiniteGrp.{0} :=
  FiniteGrp.of (centralTwoModel (RepCocycle j.val) j.property.choose)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem rank_four_representative_mark_count (j : Fin 68) :
    (rankFour64Representative j).rank = 4 := by
  revert j
  decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 16000 in
private theorem rank_four_representatives_cover
    (hmaps : RankFour64MapCertificatesChecked) :
    ∀ (G : FiniteGrp.{0}), Nat.card G = 64 → Group.rank G = 4 →
      ∃ j : ValidRankedRep, Nonempty (G ≃* RepGroup j) := by
  intro G hG hr
  obtain ⟨i, k, hi, hk, hvalid, ⟨e⟩⟩ :=
    order_sixty_four_nonsplit_root_model hG (hr.trans_le (by decide : 4 ≤ 4))
  obtain ⟨r, hparent, hroot⟩ := order64_rank_four_root_isom_source_cover i k (hi.trans hr) hk
  let p := order64RankFourRootIsomData[r.val]
  let E (a : Fin 90) (b : ℕ) := ∃ h : IsCentralTwoCocycle (order64DecodedCocycle a b),
    Nonempty (G ≃* centralTwoModel (order64DecodedCocycle a b) h)
  have hE : E (order128Certificate p.1).parentIndex (order128Certificate p.1).parentRoot := by
    change E (order128Certificate order64RankFourRootIsomData[r.val].1).parentIndex
      (order128Certificate order64RankFourRootIsomData[r.val].1).parentRoot
    rw [hparent, hroot]
    exact ⟨hvalid, ⟨e.symm⟩⟩
  have hsize : order64RankFourRootIsomData.size = 137 := by decide +kernel
  let r' : Fin 137 := Fin.cast hsize r
  have hentry : order64RankFourRootIsomData[r'.val]! = p := by
    change order64RankFourRootIsomData[r.val]! = order64RankFourRootIsomData[r.val]
    exact getElem!_pos order64RankFourRootIsomData r.val r.isLt
  have hrow : p.1 = order64RankFourRepresentativeIndices[p.2.1.val]! ∨
      (order128Certificate p.1).RootIsoCheck (rankFour64Representative p.2.1)
        p.2.2 order64RankFourRootInverseData[r'.val]! := by
    simpa only [order64RankFourRootIsoChecked, order64RankFourRootIsoSource,
      order64RankFourRootIsoTarget, rankFour64Representative, hentry] using hmaps r'
  have ht : E (rankFour64Representative p.2.1).parentIndex
      (rankFour64Representative p.2.1).parentRoot := by
    rcases hrow with heq | hcheck
    · unfold rankFour64Representative
      rw [← heq]
      exact hE
    · obtain ⟨hs, ⟨es⟩⟩ := hE
      obtain ⟨ht, ⟨et⟩⟩ := Order128RootChart.root_iso_of_check _ _ _ _ hcheck hs
      exact ⟨ht, ⟨es.trans et⟩⟩
  obtain ⟨ht, ⟨et⟩⟩ := ht
  let j : ValidRankedRep := ⟨p.2.1, ht, (Group.rank_congr et).symm.trans hr⟩
  exact ⟨j, ⟨et⟩⟩

private def resizeMarkedWords {Q : Type*} [Group Q] {n : ℕ}
    (e : Fin n ≃ Fin 4) (w : CentralTwoGeneratorWords Q (Fin n)) :
    CentralTwoGeneratorWords Q (Fin 4) where
  generator := w.generator ∘ e.symm
  word := fun x => (w.word x).map e
  word_one := by rw [w.word_one, List.map_nil]
  word_generator := by
    intro i
    change (w.word (w.generator (e.symm i))).map e = [i]
    rw [w.word_generator, List.map_cons, List.map_nil, e.apply_symm_apply]
  prod_word := by
    intro x
    rw [List.map_map]
    have he : (w.generator ∘ e.symm) ∘ e = w.generator := by
      funext i
      simp
    rw [he, w.prod_word]
  word_step := by
    intro x hx
    obtain ⟨p, i, hp, hi⟩ := w.word_step x hx
    refine ⟨p, e i, ?_, ?_⟩
    · change x = p * w.generator (e.symm (e i))
      rw [e.symm_apply_apply]
      exact hp
    · rw [hi, List.map_append, List.map_cons, List.map_nil]

private theorem colsNormalized_of_resizeMarkedWords {Q : Type*} [Group Q] {n : ℕ}
    (e : Fin n ≃ Fin 4) (w : CentralTwoGeneratorWords Q (Fin n))
    (c : Q → Q → ZMod 2) (h : (resizeMarkedWords e w).ColumnsNormalized c) :
    w.ColumnsNormalized c := by
  intro a i hi
  have h' := h a (e i)
  change ((w.word (a * w.generator (e.symm (e i)))).map e =
    (w.word a).map e ++ [e i]) → c a (w.generator (e.symm (e i))) = 0 at h'
  rw [e.symm_apply_apply] at h'
  apply h'
  rw [hi, List.map_append, List.map_cons, List.map_nil]

private noncomputable def rankFourWords (hpivots : RankFour64PivotCertificatesChecked)
    (j : ValidRankedRep) :
    CentralTwoGeneratorWords (RepGroup j) (Fin (rankFour64Representative j.val).rank) :=
  (Order128RootChart.normalized_cocycle_card_le_of_prefix_products _ _
    (hpivots j.val) j.property.choose).choose

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem rank_four_representative_dimension_ge (j : Fin 68) :
    2 ≤ (rankFour64Representative j).freeCount := by
  revert j
  decide +kernel

/-- The rank-four mixed central descent class count needs pivot checks for
only the sixty-eight verified order-64 representatives. -/
theorem order512_rank_four_mixed_central_descent_le_of_certificates
    (hpivots : RankFour64PivotCertificatesChecked) :
    gWith HasRankFourMixedCentralDescent 512 ≤ 3919157657600 := by
  classical
  let μ (j : ValidRankedRep) := (rankFour64Representative j.val).freeCount
  let e (j : ValidRankedRep) := finCongr (rank_four_representative_mark_count j.val)
  let w (j : ValidRankedRep) := resizeMarkedWords (e j) (rankFourWords hpivots j)
  let q (j : ValidRankedRep) : FreeGroup (Fin 4) →* RepGroup j := FreeGroup.lift (w j).generator
  have hq (j : ValidRankedRep) : Function.Surjective (q j) := by
    intro x
    refine ⟨(((w j).word x).map FreeGroup.of).prod, ?_⟩
    rw [map_list_prod, List.map_map]
    change (((w j).word x).map (fun i => q j (FreeGroup.of i))).prod = x
    simpa only [q, FreeGroup.lift_apply_of] using (w j).prod_word x
  have hcard (j : ValidRankedRep) : Nat.card (RepGroup j) = 64 := by
    change Nat.card (OrderSixtyFourParent (rankFour64Representative j.val).parentIndex × ZMod 2) = 64
    rw [Nat.card_prod, Nat.card_congr (order64ParentEquiv _), Nat.card_fin, Nat.card_zmod]
  have hPhi (j : ValidRankedRep) : (q j).ker ≤ exponentTwoLayer ⊤ :=
    free_ker_le_exponentTwoLayer_of_rank (Nat.card_fin 4) (RepGroup j)
      (a := 6) (hcard j) j.property.choose_spec (q j) (hq j)
  have hμ (j : ValidRankedRep) : Module.finrank (ZMod 2) (ExponentTwoLayerSpace (q j).ker) ≤ μ j := by
    apply marked_relation_layer_finrank_le_of_cocycle_card (w j)
    have hcap := (Order128RootChart.normalized_cocycle_card_le_of_prefix_products _ _
      (hpivots j.val) j.property.choose).choose_spec
    let p (c : {c // IsCentralTwoCocycle c ∧ (w j).ColumnsNormalized c}) :
        {c // IsCentralTwoCocycle c ∧ (rankFourWords hpivots j).ColumnsNormalized c} :=
      ⟨c.val, c.property.1, colsNormalized_of_resizeMarkedWords _ _ _ c.property.2⟩
    have hi : Function.Injective p := by
      intro a b h
      have he : (p a).val = (p b).val := Subtype.ext_iff.mp h
      exact Subtype.ext he
    exact (Nat.card_le_card_of_injective p hi).trans hcap
  have h := order512_rank_four_mixed_central_descent_le RepGroup hcard q hq hPhi μ
    (fun j => rank_four_representative_dimension_ge j.val) hμ
    (rank_four_representatives_cover order64RankFourRootIsochecked_or_same)
  change _ ≤ 2 * (1959578828800 : ℕ)
  refine h.trans (Nat.mul_le_mul_left 2 ?_)
  calc
    _ = ∑ j ∈ (univ : Finset (Fin 68)).filter (fun j =>
        ∃ h : IsCentralTwoCocycle (RepCocycle j), Group.rank (centralTwoModel (RepCocycle j) h) = 4),
        2 ^ (3 * (rankFour64Representative j).freeCount + 6) := by
      exact (sum_subtype (p := fun j =>
        ∃ h : IsCentralTwoCocycle (RepCocycle j), Group.rank (centralTwoModel (RepCocycle j) h) = 4)
        (univ.filter fun j => ∃ h : IsCentralTwoCocycle (RepCocycle j),
          Group.rank (centralTwoModel (RepCocycle j) h) = 4)
        (fun _ => by simp) (fun j => 2 ^ (3 * (rankFour64Representative j).freeCount + 6))).symm
    _ ≤ ∑ j : Fin 68, 2 ^ (3 * (rankFour64Representative j).freeCount + 6) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    _ = _ := order64_rank_four_representative_weight_sum_offset_six

end Erdos1160

/-- info: 'Erdos1160.order512_rank_four_mixed_central_descent_le_of_certificates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order512_rank_four_mixed_central_descent_le_of_certificates
