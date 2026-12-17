module

public import Erdos1160.HigmanSimsThirdSixteenCharts
public import Erdos1160.HigmanSimsThirdAtLeastSixteen
import all Erdos1160.HigmanOrdinaryBinaryThirdComparison
import all Erdos1160.RefinedBounds

/-! # The remaining ordinary third subgroup has order at least thirty-two -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

open Higman Higman.CyclicChartAttachment Subgroup

/-- The unpaid groups exclude the subset-encoded raw charts and have ordinary third subgroup of order at least thirty-two. -/
def OrdinaryThirdAtLeastThirtyTwoRemainder (m : ℕ) (G : FiniteGrp.{0}) : Prop :=
  OrdinaryThirdAtLeastSixteenRemainder m G ∧ ¬ HasSimsSubsetLogProfile m G ∧
    32 ≤ Nat.card ((⊤ : Subgroup G).lowerCentralSeries 2)

/-- The subset-encoded raw and parity codes and the eight-wedge codes use one Higman allowance. -/
theorem gWith_simsLog_or_eightWedge_or_subsetLog_le_higman {m : ℕ} (hm : 256≤m) :
    (gWith (fun G => HasSimsLogProfile m G ∨ HasSimsEightWedgeProfile m G ∨ HasSimsSubsetLogProfile m G)
      (2^m):ℝ) ≤ 2^(higmanExponent (m+1)-m) := by
  have h := gWith_le_add_of_cover (2^m) (P := fun G => HasSimsLogProfile m G ∨ HasSimsEightWedgeProfile m G ∨ HasSimsSubsetLogProfile m G)
    (Q := HasSimsSubsetLogProfile m) (R := HasSimsEightWedgeProfile m) (by
      rintro G (hp | hw | hr)
      · exact Or.inl (hp.rankLog hm).subsetLog
      · exact Or.inr hw
      · exact Or.inl hr)
  apply (Nat.cast_le (α := ℝ)).mpr h |>.trans
  rw [Nat.cast_add]
  refine (add_le_add (gWith_simsSubsetLogProfile_le_half hm) (gWith_simsEightWedgeProfile_le_half hm)).trans_eq ?_
  calc
    _ = (2:ℝ)^((1:ℝ))*2^(higmanExponent (m+1)-m-1) := by rw [Real.rpow_one,two_mul]
    _ = _ := by rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]; congr 1; ring

/-- The seven-allowance premise needs only ordinary third subgroups of order at least thirty-two. -/
theorem powerUpperBound_257_sixteen_of_ordinary_third_at_least_thirtytwo
    (h : ∀ n, 256 ≤ n → n < 3007000000000 →
      (gWith (OrdinaryThirdAtLeastThirtyTwoRemainder n) (2^n):ℝ) ≤ 7*(2:ℝ)^(higmanExponent (n+1)-n)) :
    PowerUpperBound 257 16 := by
  apply powerUpperBound_of_nonabelian (C := 15) (by decide)
  apply nonabelianPowerBound_of_middleRank (C := 9) (by decide)
  apply nonabelianMiddleRankPowerBound_of_deep_ordinary_third_and_family (C := 7)
    (fun n G => HasSimsEightWedgeProfile n G ∨ HasSimsSubsetLogProfile n G)
    (fun _ => gWith_simsLog_or_eightWedge_or_subsetLog_le_higman)
  intro n hn hcut
  apply le_trans _ (h n hn hcut)
  apply (Nat.cast_le (α := ℝ)).mpr (Higman.gWith_le_of_order_cover ?_)
  rintro G hG ⟨hD,hr⟩
  let N := (⊤ : Subgroup G).lowerCentralSeries 2
  have hthin : ThinSecondMiddleRankRemainder n G :=
    ⟨hD,fun hp => hD.2.1 (hasSimsLogProfile_of_third_breadth hn hG hp)⟩
  have hfour := hthin.ordinary_third_bounds hn hG
  have hN : 4≤Nat.card N := hfour.1
  have hw : ¬ HasSimsEightWedgeProfile n G := fun h => hr (Or.inl h)
  have hsubset : ¬ HasSimsSubsetLogProfile n G := fun h => hr (Or.inr h)
  have hraw : ¬ HasSimsRankLogProfile n G := fun h => hsubset h.subsetLog
  have hmid : NonabelianMiddleRankFamily n G := hD.1.1.1.1.1.1
  have hlarge : 32≤Nat.card N := by
    obtain ⟨k,hk⟩ := ((IsPGroup.of_card hG).to_subgroup N).exists_card_eq
    by_cases hk5 : 5≤k
    · rw [hk]; exact Nat.pow_le_pow_right (n := 2) (by decide) hk5
    have hcases : k=2 ∨ k=3 ∨ k=4 := by
      by_contra hc
      have hh : 2^k≤2^1 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    rcases hcases with h2 | h3 | h4
    · have h4 : Nat.card N=4 := by simpa only [h2,show (2:ℕ)^2=4 by decide] using hk
      by_cases hx : (Nat.card (Abelianization G)).log2≤Group.rank G
      · have he := binary_third_eq_ordinary_of_minimal_abelianization hG hx
        have ht : Nat.card (ThirdLayer G)=2^2 := he ▸ h4
        have := three_le_binary_third_height hmid ht
        omega
      · exact False.elim ((log_or_eightWedge_of_third_four hn hG (by omega) h4).elim hD.2.1 hw)
    · have h8 : Nat.card N=8 := by simpa only [h3,show (2:ℕ)^3=8 by decide] using hk
      by_cases hx : (Nat.card (Abelianization G)).log2≤Group.rank G
      · exact False.elim ((rankLog_or_eightWedge_of_binary_third_eight hn hG hmid hx h8).elim hraw hw)
      · exact False.elim ((log_or_eightWedge_of_third_eight hn hG (by omega) h8).elim hD.2.1 hw)
    · have h16 : Nat.card N=16 := by simpa only [h4,show (2:ℕ)^4=16 by decide] using hk
      exact False.elim ((subsetLog_or_eightWedge_of_third_sixteen hn hG h16).elim hsubset hw)
  exact ⟨⟨⟨⟨hthin,hfour⟩,hw,(by decide : 8≤32).trans hlarge⟩,hraw,(by decide : 16≤32).trans hlarge⟩,
    hsubset,hlarge⟩

end Erdos1160

/-- info: 'Erdos1160.powerUpperBound_257_sixteen_of_ordinary_third_at_least_thirtytwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.powerUpperBound_257_sixteen_of_ordinary_third_at_least_thirtytwo
