module

public import Erdos1160.OrderOneHundredTwentyEightMappedRootCount
public import Erdos1160.OrderSixtyFourRankThreeRootIsoCheckComplete
public import Erdos1160.OrderSixtyFourRankFourRootIsoCheckComplete
public import Erdos1160.OrderSixtyFourRootIsomCoverage

/-!
# Rank-three and rank-four class counts at order 64

The checked root isomorphisms cover the nonsplit models of every group
at these ranks.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

private theorem order_sixty_four_rank_le_root_representative_count {d n : ℕ} (hd : d ≤ 4)
    (rep : Fin n → Order128RootChart) (maps : Array (Fin 1060 × Fin n × ℕ)) (inverse : Array ℕ)
    (hsource : Order128MappedRootSourceCover d maps)
    (hmap : Order128RootMapsChecked rep maps inverse) :
    gWith (fun G : FiniteGrp.{0} => Group.rank G = d) 64 ≤ n := by
  classical
  let cocycle (j : Fin n) := order64DecodedCocycle (rep j).parentIndex (rep j).parentRoot
  let I := {j : Fin n // IsCentralTwoCocycle (cocycle j)}
  let model (j : I) := FiniteGrp.of (centralTwoModel (cocycle j.val) j.property)
  let code (j : I) := cls (model j)
  have hcover : classesWith (fun G : FiniteGrp.{0} => Group.rank G = d) 64 ⊆
      Set.range code := by
    rintro _ ⟨G, ⟨hG, hr⟩, rfl⟩
    obtain ⟨i, k, hi, hk, hf, ⟨e⟩⟩ :=
      order_sixty_four_nonsplit_root_model hG (hr.trans_le hd)
    obtain ⟨r, hparent, hroot⟩ := hsource i k (hi.trans hr) hk
    subst i
    subst k
    let row := maps[r.val]
    let source := order128Certificate row.1
    obtain ⟨hrep, ⟨f⟩⟩ : ∃ hrep : IsCentralTwoCocycle (cocycle row.2.1),
        Nonempty (centralTwoModel (order64DecodedCocycle source.parentIndex source.parentRoot) hf ≃*
          centralTwoModel (cocycle row.2.1) hrep) := by
      rcases hmap r with h | h
      · change source = rep row.2.1 at h
        change ∃ hrep : IsCentralTwoCocycle
            (order64DecodedCocycle (rep row.2.1).parentIndex (rep row.2.1).parentRoot),
          Nonempty (centralTwoModel (order64DecodedCocycle source.parentIndex source.parentRoot) hf ≃*
            centralTwoModel (order64DecodedCocycle (rep row.2.1).parentIndex
              (rep row.2.1).parentRoot) hrep)
        rw [← h]
        exact ⟨hf, ⟨MulEquiv.refl _⟩⟩
      · exact Order128RootChart.root_iso_of_check source (rep row.2.1) row.2.2 inverse[r.val]! h hf
    exact ⟨⟨row.2.1, hrep⟩, (cls_eq_iff _ G).mpr ⟨f.symm.trans e⟩⟩
  calc
    _ ≤ (Set.range code).ncard := Set.ncard_le_ncard hcover (Set.finite_range code)
    _ ≤ Nat.card I := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ ≤ Nat.card (Fin n) := Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    _ = n := Nat.card_fin n

set_option maxRecDepth 16000 in
private theorem checkedRankThreeRootMaps :
    Order128RootMapsChecked order128RankThreeRepresentative
      order64RankThreeRootIsomData order64RankThreeRootInverseData := by
  intro r
  have hlen : order64RankThreeRootIsomData.size = 717 := by decide +kernel
  let r' : Fin 717 := ⟨r.val, by rw [← hlen]; exact r.isLt⟩
  let row := order64RankThreeRootIsomData[r.val]
  have hentry : order64RankThreeRootIsomData[r'.val]! = row :=
    getElem!_pos order64RankThreeRootIsomData r.val r.isLt
  have hmaps : row.1 = order64RankThreeRepresentativeIndices[row.2.1.val]! ∨
      (order128Certificate row.1).RootIsoCheck (order128RankThreeRepresentative row.2.1)
        row.2.2 order64RankThreeRootInverseData[r.val]! := by
    simpa only [order64RankThreeRootIsoSource, order64RankThreeRootIsoTarget,
      order64RankThreeRootIsoChecked, order128RankThreeRepresentative, hentry, r'] using
      order64RankThreeRootIsochecked_or_same r'
  exact hmaps.imp (congrArg order128Certificate) id

set_option maxRecDepth 16000 in
private theorem checkedRankFourRootMaps :
    Order128RootMapsChecked order128RankFourRepresentative
      order64RankFourRootIsomData order64RankFourRootInverseData := by
  intro r
  have hlen : order64RankFourRootIsomData.size = 137 := by decide +kernel
  let r' : Fin 137 := ⟨r.val, by rw [← hlen]; exact r.isLt⟩
  let row := order64RankFourRootIsomData[r.val]
  have hentry : order64RankFourRootIsomData[r'.val]! = row :=
    getElem!_pos order64RankFourRootIsomData r.val r.isLt
  have hmaps : row.1 = order64RankFourRepresentativeIndices[row.2.1.val]! ∨
      (order128Certificate row.1).RootIsoCheck (order128RankFourRepresentative row.2.1)
        row.2.2 order64RankFourRootInverseData[r.val]! := by
    simpa only [order64RankFourRootIsoSource, order64RankFourRootIsoTarget,
      order64RankFourRootIsoChecked, order128RankFourRepresentative, hentry, r'] using
      order64RankFourRootIsochecked_or_same r'
  exact hmaps.imp (congrArg order128Certificate) id

/-- The checked isomorphisms leave at most 137 rank-three classes and 68
rank-four classes of order 64. -/
theorem order_sixty_four_deduplicated_rank_caps :
    gWith (fun G : FiniteGrp.{0} => Group.rank G = 3) 64 ≤ 137 ∧
    gWith (fun G : FiniteGrp.{0} => Group.rank G = 4) 64 ≤ 68 :=
  ⟨order_sixty_four_rank_le_root_representative_count (by decide) _ _ _
      order64_rank_three_root_isom_source_cover checkedRankThreeRootMaps,
    order_sixty_four_rank_le_root_representative_count (by decide) _ _ _
      order64_rank_four_root_isom_source_cover checkedRankFourRootMaps⟩

end Erdos1160

/-- info: 'Erdos1160.order_sixty_four_deduplicated_rank_caps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order_sixty_four_deduplicated_rank_caps
