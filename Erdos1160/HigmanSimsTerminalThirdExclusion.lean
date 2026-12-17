module

public import Erdos1160.HigmanSimsBinaryOrdinaryChain
import all Erdos1160.HigmanSimsBinaryOrdinaryChain
import Erdos1160.HigmanCentralElementaryThirdLayerScalarRankCover
import Erdos1160.HigmanSmallCentralElementaryScalarTailUnion

/-!
# Exclude terminal small third groups from the middle-rank remainder
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman.SimsOuterProfile.Witness

open CyclicChartAttachment Subgroup

variable {m d c : ℕ} {P : SimsOuterProfile m d c} {G : FiniteGrp.{0}} [Group.IsNilpotent G]

/-- If the third ordinary factor already has the order of the whole third
group, the central elementary third-layer estimates apply to that group. -/
theorem third_height_ne_whole_tail_of_middleRank (W : P.Witness G)
    (hcard : Nat.card G = 2^m) (hc : 3 ≤ c) (h₁ : ∀ j, P.radixExponent 1 j = 1)
    (hm : 640 ≤ m) (hwidth : 48*(m-d-P.layout.layerSize 2) ≤ m) (hG : NonabelianMiddleRankFamily m G) :
    P.height 3 ≠ m-d-P.layout.layerSize 2 := by
  let H := m-d-P.layout.layerSize 2
  intro ht
  have hK : Nat.card (ThirdLayer G) = 2^H := W.card_thirdLayer_eq hcard hc h₁
  have h3 : 3 ≤ H := W.three_le_higherHeight_of_middleRank hcard hc h₁ hG
  have hγ : ThirdLayer G = simsWeightSubgroup G 3 := by
    change exponentTwoLayer (exponentTwoLayer ((⊤ : Subgroup G).lowerCentralSeries 0)) = _
    rw [W.exponentTwoLayer_lowerCentralSeries h₁ 0, W.exponentTwoLayer_lowerCentralSeries h₁ 1]
  have hstep := W.card_weight_step 2
  change Nat.card (simsWeightSubgroup G 3) = 2^(P.height 3)*Nat.card (simsWeightSubgroup G 4) at hstep
  rw [← hγ, hK, ht] at hstep
  have hone : Nat.card (simsWeightSubgroup G 4) = 1 :=
    Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^H) (hstep.symm.trans (Nat.mul_one _).symm)
  have hbot : simsWeightSubgroup G 4 = ⊥ := by
    by_contra h
    have he := (simsWeightSubgroup G 4).one_lt_card_iff_ne_bot.mpr h
    omega
  have hlayer : exponentTwoLayer (ThirdLayer G) = ⊥ := by
    rw [hγ]
    exact (W.exponentTwoLayer_lowerCentralSeries h₁ 2).trans hbot
  have hcent : ThirdLayer G ≤ center G := commutator_top_right_eq_bot_iff_le_center.mp
    (le_bot_iff.mp ((show ⁅ThirdLayer G, ⊤⁆ ≤ exponentTwoLayer (ThirdLayer G) from le_sup_left).trans hlayer.le))
  have hsq (x : G) (hx : x ∈ ThirdLayer G) : x^2=1 := hlayer.le (square_mem_exponentTwoLayer hx)
  have hR : ¬ SecondLayer G ≤ center G := hG.2.2.2.2
  apply hG.2.2.1
  by_cases he : H=3
  · exact Or.inr (Or.inr (Or.inl ⟨hR, hcent, by simpa [he] using hK, hsq⟩))
  by_cases hf : H=4
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hR, hcent, by simpa [hf] using hK, hsq⟩)))))
  have ht' : H-1+1=H := by omega
  have hcase : HasNoncentralSecondLayerAndCentralElementaryThirdLayer (H-1) G :=
    ⟨hR, hcent, by simpa only [ht'] using hK, hsq⟩
  rcases centralElementaryThirdLayer_noncentral_cover (b := 1) hcase with low | ⟨a, ha, hb, _⟩ | high
  · have hr := hG.2.1
    right; right; right; right; right; right; right
    exact ⟨H-1, by omega, low, by omega⟩
  · omega
  · right; right; right; right; right; right; left
    exact Or.inr ⟨hm, H-1, by omega, by simpa only [ht'] using hwidth, high⟩

end Erdos1160.Higman.SimsOuterProfile.Witness

/--
info: 'Erdos1160.Higman.SimsOuterProfile.Witness.third_height_ne_whole_tail_of_middleRank' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.SimsOuterProfile.Witness.third_height_ne_whole_tail_of_middleRank
