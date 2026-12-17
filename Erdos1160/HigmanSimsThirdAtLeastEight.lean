module

public import Erdos1160.HigmanSimsThirdFourCharts
public import Erdos1160.HigmanOrdinaryBinaryThirdComparison
import all Erdos1160.HigmanOrdinaryBinaryThirdComparison
import all Erdos1160.HigmanSimsBinaryOrdinaryChain
import all Erdos1160.RefinedBounds

/-! # The finite middle-rank count starts at ordinary third order eight -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

open Higman Higman.CyclicChartAttachment Subgroup

/-- At zero abelianization excess the exponent-two and ordinary third subgroups agree. -/
theorem binary_third_eq_ordinary_of_minimal_abelianization {m : ℕ} {G : FiniteGrp.{0}} (hG : Nat.card G=2^m)
    (hx : (Nat.card (Abelianization G)).log2 ≤ Group.rank G) :
    ThirdLayer G=(⊤ : Subgroup G).lowerCentralSeries 2 := by
  let d := Group.rank G
  let : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
  obtain ⟨_,⟨C⟩⟩ := exists_simsPrescribedChart (IsPGroup.of_card hG)
  obtain ⟨P,W,_,_,_,_,_⟩ := C.exists_outerProfile hG (d := d) rfl (C.weight_le_of_card hG)
  rw [W.card_abelianization,Nat.log2_two_pow] at hx
  have h₁ (j : Fin (P.layout.layerSize 1)) : P.radixExponent 1 j=1 := by
    have hpos (i : Fin (P.layout.layerSize 1)) : 1 ≤ P.radixExponent 1 i := P.1.one_le_blocksFun _
    by_contra hn
    have hu := Finset.sum_lt_sum (s := Finset.univ) (g := P.radixExponent 1) (f := fun _ => 1)
      (fun i _ => hpos i) ⟨j,Finset.mem_univ j,lt_of_le_of_ne (hpos j) (Ne.symm hn)⟩
    have hgt : d < P.height 1 := by
      change d < ∑ i, P.radixExponent 1 i
      simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
        P.2.1.property,Nat.cast_id] using hu
    exact (not_lt_of_ge hx) hgt
  change exponentTwoLayer (exponentTwoLayer ((⊤ : Subgroup G).lowerCentralSeries 0))=_
  rw [W.exponentTwoLayer_lowerCentralSeries h₁ 0,W.exponentTwoLayer_lowerCentralSeries h₁ 1]

/-- The unpaid groups have ordinary third subgroup of order at least eight. -/
def OrdinaryThirdAtLeastEightRemainder (m : ℕ) (G : FiniteGrp.{0}) : Prop :=
  OrdinaryThirdAtLeastFourRemainder m G ∧ ¬ HasSimsEightWedgeProfile m G ∧
    8 ≤ Nat.card ((⊤ : Subgroup G).lowerCentralSeries 2)

/-- The seven-allowance premise retains only groups whose ordinary third subgroup has order at least eight. -/
theorem powerUpperBound_257_sixteen_of_ordinary_third_at_least_eight
    (h : ∀ n, 256 ≤ n → n < 3007000000000 →
      (gWith (OrdinaryThirdAtLeastEightRemainder n) (2^n) : ℝ) ≤ 7*(2:ℝ)^(higmanExponent (n+1)-n)) :
    PowerUpperBound 257 16 := by
  apply powerUpperBound_of_nonabelian (C := 15) (by decide)
  apply nonabelianPowerBound_of_middleRank (C := 9) (by decide)
  apply nonabelianMiddleRankPowerBound_of_deep_ordinary_third_and_family (C := 7) HasSimsEightWedgeProfile
    (fun _ => gWith_simsLog_or_eightWedge_le_higman)
  intro n hn hcut
  apply le_trans _ (h n hn hcut)
  apply (Nat.cast_le (α := ℝ)).mpr (Higman.gWith_le_of_order_cover ?_)
  rintro G hG ⟨hD,hw⟩
  let N := (⊤ : Subgroup G).lowerCentralSeries 2
  have hthin : ThinSecondMiddleRankRemainder n G :=
    ⟨hD,fun hp => hD.2.1 (hasSimsLogProfile_of_third_breadth hn hG hp)⟩
  have hfour := hthin.ordinary_third_bounds hn hG
  have hlow : 4≤Nat.card N := hfour.1
  refine ⟨⟨hthin,hfour⟩,hw,?_⟩
  obtain ⟨k,hk⟩ := ((IsPGroup.of_card hG).to_subgroup N).exists_card_eq
  by_cases h3 : 3≤k
  · rw [hk]; exact Nat.pow_le_pow_right (n := 2) (by decide) h3
  have hk2 : 2 ≤ k := by
    by_contra! hlow'
    have hle : 2^k ≤ 2^1 := Nat.pow_le_pow_right (by decide) (by omega)
    rw [hk] at hlow
    omega
  have hN : Nat.card N=4 := by simpa only [show k=2 by omega,show (2:ℕ)^2=4 by decide] using hk
  by_cases hx : (Nat.card (Abelianization G)).log2 ≤ Group.rank G
  · have he := binary_third_eq_ordinary_of_minimal_abelianization hG hx
    have ht : Nat.card (ThirdLayer G)=2^2 := he ▸ hN
    have hmid : NonabelianMiddleRankFamily n G := hD.1.1.1.1.1.1
    have := three_le_binary_third_height hmid ht
    omega
  · exact False.elim ((log_or_eightWedge_of_third_four hn hG (by omega) hN).elim hD.2.1 hw)

end Erdos1160

/-- info: 'Erdos1160.powerUpperBound_257_sixteen_of_ordinary_third_at_least_eight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.powerUpperBound_257_sixteen_of_ordinary_third_at_least_eight
