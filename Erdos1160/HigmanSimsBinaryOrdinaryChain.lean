module

public import Erdos1160.HigmanCyclicChartAttachmentBasics
public import Erdos1160.HigmanSimsSecondRadix
public import Erdos1160.RefinedBounds
import all Erdos1160.HigmanSimsBinarySquareRelation
import Erdos1160.HigmanSimsCurrentLayerSizes
import Erdos1160.HigmanSimsCommonFirstDepth

/-!
# Read the exponent-two chain from an elementary ordinary chart
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman.SimsOuterProfile.Witness

open CyclicChartAttachment Subgroup

variable {m d c : ℕ} {P : SimsOuterProfile m d c} {G : Type*} [Group G] [Finite G]
  [Group.IsNilpotent G] (W : P.Witness G)

attribute [local instance] simsReadLayerCommGroup

include W in
/-- All ordinary factors of a binary-first realized chart are killed by
squaring. Thus each exponent-two step is exactly the ordinary successor. -/
theorem exponentTwoLayer_lowerCentralSeries (h₁ : ∀ j, P.radixExponent 1 j = 1) (i : ℕ) :
    exponentTwoLayer ((⊤ : Subgroup G).lowerCentralSeries i) =
      (⊤ : Subgroup G).lowerCentralSeries (i+1) := by
  obtain ⟨e,_⟩ := W.exists_binaryLayerCoordinates i (W.radix_one_of_binaryFirst h₁ (by omega))
  have hb := layer_binary e
  rw [exponentTwoLayer,lowerCentralSeries_succ,sup_eq_left]
  apply normalClosure_le_normal
  rintro _ ⟨x,hx,rfl⟩
  exact (squareNext hb (⟨x,hx⟩ : simsWeightSubgroup G (i+1))).property

omit [Group.IsNilpotent G] in
include W in
private theorem card_weight_step (i : ℕ) :
    Nat.card (simsWeightSubgroup G (i+1)) =
      2^P.height (i+1)*Nat.card (simsWeightSubgroup G (i+2)) := by
  let f := simsWeightStripMap G (i+1) (i+2)
  have hq := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f
    (simsWeightStripMap_surjective G (i+1) (i+2))).toEquiv
  have hk : Nat.card f.ker = Nat.card (simsWeightSubgroup G (i+2)) := by
    dsimp only [f]; rw [simsWeightStripMap_ker]
    exact Nat.card_congr (subgroupOfEquivOfLe (simsWeightSubgroup_antitone (G := G)
      (Nat.le_succ (i+1)))).toEquiv
  have ha := W.chart.actual.card_homogeneousLayer_eq_two_pow (by omega : 0 < i+1)
  rw [W.radix] at ha
  change Nat.card (simsWeightStrip G (i+1) (i+2)) = 2^P.height (i+1) at ha
  rw [f.ker.card_eq_card_quotient_mul_card_subgroup, hq, hk, ha]

include W in
/-- The exponent of the intrinsic third group is the entire ordinary tail
height above the second weight. -/
theorem card_thirdLayer_eq (hcard : Nat.card G = 2^m) (hc : 3 ≤ c)
    (h₁ : ∀ j, P.radixExponent 1 j = 1) :
    Nat.card (ThirdLayer G) = 2^(m-d-P.layout.layerSize 2) := by
  have h₂ := W.second_radix_one_of_binaryFirst h₁
  have h1 : P.height 1 = d := by
    change (∑ j, P.radixExponent 1 j) = d
    simp [h₁,P.2.1.property]
  have h2 : P.height 2 = P.layout.layerSize 2 := by
    change (∑ j, P.radixExponent 2 j) = _
    simp [h₂]
  have hr := secondRank_le_orderComplement (P := P) hc h₁ h₂
  have hbase := W.card_weight_step 0
  change Nat.card (⊤ : Subgroup G) = 2^(P.height 1)*Nat.card (simsWeightSubgroup G 2) at hbase
  rw [Nat.card_congr (Subgroup.topEquiv (G := G)).toEquiv,hcard,h1,W.card_weight_step 1,h2] at hbase
  have hterms : ThirdLayer G = simsWeightSubgroup G 3 := by
    change exponentTwoLayer (exponentTwoLayer ((⊤ : Subgroup G).lowerCentralSeries 0)) = _
    rw [W.exponentTwoLayer_lowerCentralSeries h₁ 0,W.exponentTwoLayer_lowerCentralSeries h₁ 1]
  have hd : d ≤ m := by
    have hsum := sum_simsRadixProfileHeight P.1 P.2.1
    have hi : 1 ∈ Finset.Icc 1 c := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have hx := Finset.single_le_sum (f := P.height) (fun k _ => Nat.zero_le (P.height k)) hi
    change (∑ j ∈ Finset.Icc 1 c, P.height j) = m at hsum
    omega
  have hm : m=d+P.layout.layerSize 2+(m-d-P.layout.layerSize 2) := by omega
  rw [hterms]
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^(d+P.layout.layerSize 2))
  calc
    _ = 2^m := by rw [pow_add,Nat.mul_assoc]; exact hbase.symm
    _ = _ := by conv_lhs => rw [hm,pow_add]

/-- A binary chart in the existing middle-rank remainder has third group
of order at least eight. -/
theorem three_le_higherHeight_of_middleRank {G : FiniteGrp.{0}} [Group.IsNilpotent G]
    (W : P.Witness G) (hcard : Nat.card G = 2^m) (hc : 3 ≤ c)
    (h₁ : ∀ j, P.radixExponent 1 j = 1) (hG : NonabelianMiddleRankFamily m G) :
    3 ≤ m-d-P.layout.layerSize 2 := by
  let H := m-d-P.layout.layerSize 2
  have hK : Nat.card (ThirdLayer G) = 2^H := W.card_thirdLayer_eq hcard hc h₁
  have hR : ¬ SecondLayer G ≤ center G := hG.2.2.2.2
  have hskip := hG.2.2.1
  by_contra! h
  have hcases : H=0 ∨ H=1 ∨ H=2 := by dsimp only [H]; omega
  rcases hcases with he | he | he
  · rw [he,pow_zero] at hK
    have hbot : ThirdLayer G = ⊥ := by
      by_contra hne
      have := (ThirdLayer G).one_lt_card_iff_ne_bot.mpr hne
      omega
    apply hR
    apply commutator_top_right_eq_bot_iff_le_center.mp
    exact le_bot_iff.mp ((show ⁅SecondLayer G,⊤⁆ ≤ ThirdLayer G from le_sup_left).trans hbot.le)
  · apply hskip
    exact Or.inl ⟨by simpa [he] using hK,hR⟩
  · by_cases hcentral : ThirdLayer G ≤ center G
    · apply hskip
      exact Or.inr (Or.inl ⟨hR,hcentral,by simpa [he] using hK⟩)
    · apply hskip
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by simpa [he] using hK,hcentral⟩)))

end Erdos1160.Higman.SimsOuterProfile.Witness

/--
info: 'Erdos1160.Higman.SimsOuterProfile.Witness.three_le_higherHeight_of_middleRank' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.SimsOuterProfile.Witness.three_le_higherHeight_of_middleRank
