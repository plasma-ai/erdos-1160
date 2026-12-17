module

public import Erdos1160.OrderOneHundredTwentyEightCertificateChecks
public import Erdos1160.OrderOneHundredTwentyEightCertificates
public import Erdos1160.OrderOneHundredTwentyEightIndexedRootCount
public import Erdos1160.OrderSixtyFourRankFourRootIsomData
public import Erdos1160.OrderSixtyFourRankThreeRootIsomData
public import Erdos1160.OrderSixtyFourRootIsoCheck
import all Erdos1160.IndexedCentralTwoForwardCover
import all Erdos1160.OrderOneHundredTwentyEightMiddleRankCount

/-!
# Order-128 counts over isomorphic quotient roots

An isomorphism from a nonsplit root to a selected representative transports
the quotient before applying the fixed-quotient extension count. Each
representative's count enters the sum once.
-/

@[expose] public section

open CategoryTheory Finset

namespace Erdos1160

/-- The root indices named in the map rows cover all quotient roots of rank `d`. -/
def Order128MappedRootSourceCover {n : ℕ} (d : ℕ)
    (maps : Array (Fin 1060 × Fin n × ℕ)) : Prop :=
  ∀ i k, order64ChartRank i = d → k ∈ (order64OrbitChart i).nonsplitRoots →
    ∃ r : Fin maps.size,
      (order128Certificate maps[r.val].1).parentIndex = i ∧
        (order128Certificate maps[r.val].1).parentRoot = k

/-- A root is its own representative or has a checked packed isomorphism to it. -/
def Order128RootMapsChecked {n : ℕ} (rep : Fin n → Order128RootChart)
    (maps : Array (Fin 1060 × Fin n × ℕ)) (inverse : Array ℕ) : Prop :=
  ∀ r : Fin maps.size,
    let row := maps[r.val]
    order128Certificate row.1 = rep row.2.1 ∨
      (order128Certificate row.1).RootIsoCheck (rep row.2.1) row.2.2 inverse[r.val]!

/-- The representative extension caps bound the number of groups of order
128 of a given generator rank when the root maps are checked. -/
theorem g_one_hundred_twenty_eight_rank_le_sum_mapped_root_counts {d n : ℕ} (hd : d ≤ 4)
    (rep : Fin n → Order128RootChart) (maps : Array (Fin 1060 × Fin n × ℕ)) (inverse : Array ℕ)
    (hsource : Order128MappedRootSourceCover d maps)
    (hmap : Order128RootMapsChecked rep maps inverse)
    (hcap : ∀ j, (rep j).Checked) :
    gWith (fun G : FiniteGrp.{0} => Group.rank G = d) 128 ≤ ∑ j, 2 ^ (rep j).freeCount := by
  classical
  let C := Quotient (isIsomorphicSetoid FiniteGrp.{0})
  let X : Set C := classesWith (fun G : FiniteGrp.{0} => Group.rank G = d) 128
  let cocycle (j : Fin n) := order64DecodedCocycle (rep j).parentIndex (rep j).parentRoot
  let Y (j : Fin n) : Set C :=
    {c | ∃ hf : IsCentralTwoCocycle (cocycle j),
      c ∈ classesWith (ExtensionOfKernelOrder 2 (centralTwoModel (cocycle j) hf)) 128}
  have hfinite (j : Fin n) : (Y j).Finite := by
    apply (classes_finite 128).subset
    rintro _ ⟨_, G, ⟨hG, _⟩, rfl⟩
    exact ⟨G, hG, rfl⟩
  have hcover (c : C) (hc : c ∈ X) : ∃ j, c ∈ Y j := by
    obtain ⟨G, ⟨hG, hr⟩, rfl⟩ := hc
    obtain ⟨Z, hcenter, hZ, _, hcard, hRank⟩ :=
      order_one_hundred_twenty_eight_central_frattini_quotient hG (by omega)
    let : Z.Normal := Subgroup.normal_of_le_center hcenter
    obtain ⟨i, k, hi, hk, hf, ⟨e⟩⟩ :=
      order_sixty_four_nonsplit_root_model hcard (by omega : Group.rank (G ⧸ Z) ≤ 4)
    obtain ⟨r, hparent, hroot⟩ := hsource i k (hi.trans (hRank.trans hr)) hk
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
    have he := extensionOfKernelOrder_of_quotient (E := G) Z (e.symm.trans f)
    rw [hZ] at he
    exact ⟨row.2.1, hrep, G, ⟨hG, he⟩, rfl⟩
  refine (ncard_le_sum_of_cover X Y hfinite hcover).trans ?_
  apply sum_le_sum
  intro j _
  by_cases h : IsCentralTwoCocycle (cocycle j)
  · have he : Y j =
        classesWith (ExtensionOfKernelOrder 2 (centralTwoModel (cocycle j) h)) 128 := by
      ext c
      exact ⟨fun ⟨hc, hh⟩ => hh, fun hh => ⟨h, hh⟩⟩
    rw [he]
    exact (rep j).extension_count_le_of_prefix_products (rep j).rightProducts (hcap j) h
  · have he : Y j = ∅ := Set.eq_empty_iff_forall_notMem.mpr
        (by rintro _ ⟨h', _⟩; exact h h')
    rw [he, Set.ncard_empty]
    exact Nat.zero_le _

/-- The rank-three representative charts from the witness list. -/
def order128RankThreeRepresentative (j : Fin 137) : Order128RootChart :=
  order128Certificate order64RankThreeRepresentativeIndices[j.val]!

/-- The rank-four representative charts from the witness list. -/
def order128RankFourRepresentative (j : Fin 68) : Order128RootChart :=
  order128Certificate order64RankFourRepresentativeIndices[j.val]!

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem mapped_representative_weight_sums :
    (∑ j : Fin 137, 2 ^ (order128RankThreeRepresentative j).freeCount) = 7968 ∧
    (∑ j : Fin 68, 2 ^ (order128RankFourRepresentative j).freeCount) = 35584 := by
  decide +kernel

/-- The original rank-two charts and the mapped rank-three and rank-four
representatives give the three middle-rank caps. -/
theorem g_one_hundred_twenty_eight_middle_rank_caps_of_mapped_certificates
    (h2 : ∀ j : Fin 1060,
      order64ChartRank (order128Certificate j).parentIndex = 2 → (order128Certificate j).Checked)
    (hsource3 : Order128MappedRootSourceCover 3 order64RankThreeRootIsomData)
    (hmap3 : Order128RootMapsChecked order128RankThreeRepresentative
      order64RankThreeRootIsomData order64RankThreeRootInverseData)
    (hcap3 : ∀ j, (order128RankThreeRepresentative j).Checked)
    (hsource4 : Order128MappedRootSourceCover 4 order64RankFourRootIsomData)
    (hmap4 : Order128RootMapsChecked order128RankFourRepresentative
      order64RankFourRootIsomData order64RankFourRootInverseData)
    (hcap4 : ∀ j, (order128RankFourRepresentative j).Checked) :
    gWith (fun G : FiniteGrp.{0} => Group.rank G = 2) 128 ≤ 2816 ∧
      gWith (fun G : FiniteGrp.{0} => Group.rank G = 3) 128 ≤ 7968 ∧
      gWith (fun G : FiniteGrp.{0} => Group.rank G = 4) 128 ≤ 35584 := by
  have hrank2 := g_one_hundred_twenty_eight_rank_le_sum_certificate_counts (d := 2) (by decide)
    (fun j : RankedRoot 2 => (order128Certificate j.val).parentIndex)
    (fun j => (order128Certificate j.val).parentRoot)
    (fun j => 2 ^ (order128Certificate j.val).freeCount)
    rank_root_cover
    (fun j hf => (order128Certificate j.val).extension_count_le_of_prefix_products
      (order128Certificate j.val).rightProducts (h2 j.val j.property) hf)
  have hrank3 := g_one_hundred_twenty_eight_rank_le_sum_mapped_root_counts (by decide : 3 ≤ 4)
    _ _ _ hsource3 hmap3 hcap3
  have hrank4 := g_one_hundred_twenty_eight_rank_le_sum_mapped_root_counts (by decide : 4 ≤ 4)
    _ _ _ hsource4 hmap4 hcap4
  exact ⟨hrank2.trans_eq middle_rank_sums.1,
    hrank3.trans_eq mapped_representative_weight_sums.1,
    hrank4.trans_eq mapped_representative_weight_sums.2⟩

end Erdos1160

/-- info: 'Erdos1160.g_one_hundred_twenty_eight_rank_le_sum_mapped_root_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_one_hundred_twenty_eight_rank_le_sum_mapped_root_counts

/-- info: 'Erdos1160.g_one_hundred_twenty_eight_middle_rank_caps_of_mapped_certificates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_one_hundred_twenty_eight_middle_rank_caps_of_mapped_certificates
