module

public import Erdos1160.HigmanSimsThinSecondRemainder
import all Erdos1160.HigmanSimsSingleExcessBreadthBudget
import all Erdos1160.HigmanSimsZeroBreadthExcess
import all Erdos1160.HigmanSimsBinaryOrdinaryChain
import all Erdos1160.FiniteDyadicResidualRows

/-! # Compare the ordinary and exponent-two third subgroups at small abelianization excess -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup CyclicChartAttachment
open scoped commutatorElement

/-- When the squares of commutators lie in the ordinary third subgroup, squaring the
central image of the first exponent-two layer bounds the order of its successor. -/
theorem binary_third_card_mul_rank_le {G : Type} [Group G] [Finite G] (hp : IsPGroup 2 G)
    (hsq : ∀ x ∈ commutator G, x^2 ∈ (⊤ : Subgroup G).lowerCentralSeries 2) :
    Nat.card (ThirdLayer G)*2^(Group.rank G) ≤
      Nat.card ((⊤ : Subgroup G).lowerCentralSeries 2)*Nat.card (Abelianization G) := by
  let N := (⊤ : Subgroup G).lowerCentralSeries 2
  let D := commutator G
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let T := exponentTwoLayer R
  let q := QuotientGroup.mk' N
  have hq := QuotientGroup.mk'_surjective N
  have hd : D.map q = commutator (G ⧸ N) := by
    change Subgroup.map q (⁅(⊤ : Subgroup G),(⊤ : Subgroup G)⁆ : Subgroup G)=_
    rw [map_commutator,map_top_of_surjective q hq]
    rfl
  have hc : D.map q ≤ center (G ⧸ N) := by
    apply commutator_top_right_eq_bot_iff_le_center.mp
    rw [← map_top_of_surjective q hq,← map_commutator]
    change N.map q=⊥
    exact (Subgroup.map_eq_bot_iff (H := N)).mpr (by rw [QuotientGroup.ker_mk'])
  have hsq' (x : G ⧸ N) (hx : x ∈ D.map q) : x^2=1 := by
    obtain ⟨a,ha,rfl⟩ := hx
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (hsq a ha)
  have hR : R.map q ≤ center (G ⧸ N) := by
    dsimp only [R]
    rw [exponentTwoLayer_map _ q hq,map_top_of_surjective q hq]
    exact exponentTwoLayer_le_center_of_commutator_le hc hsq' hd.ge
  let f : R →* G ⧸ N :=
    { toFun := fun a => q a^2
      map_one' := by simp
      map_mul' := fun a b => by
        change q (a.val*b.val)^2=q a^2*q b^2
        rw [map_mul]
        exact (show Commute (q a.val) (q b.val) from
          (mem_center_iff.mp (hR (mem_map_of_mem q b.property)) (q a.val))).mul_pow 2 }
  have hfc : f.range ≤ center (G ⧸ N) := by
    rintro _ ⟨a,rfl⟩
    exact (center _).pow_mem (hR (mem_map_of_mem q a.property)) 2
  let : f.range.Normal := normal_of_le_center hfc
  have hT : T.map q ≤ f.range := by
    rw [show T.map q=exponentTwoLayer (R.map q) from exponentTwoLayer_map R q hq]
    apply sup_le
    · rw [commutator_top_right_eq_bot_iff_le_center.mpr hR]
      exact bot_le
    · apply normalClosure_le_normal
      rintro _ ⟨x,⟨a,ha,rfl⟩,rfl⟩
      exact ⟨⟨a,ha⟩,rfl⟩
  have hDR : D ≤ R := le_sup_left
  have hk : D.subgroupOf R ≤ f.ker := by
    intro a ha
    change q a.val^2=1
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (hsq a.val ha)
  have hkcard : Nat.card D ≤ Nat.card f.ker := by
    have he := Nat.card_congr (subgroupOfEquivOfLe hDR).toEquiv
    exact he ▸ card_le_of_le hk
  have hprod : Nat.card D*Nat.card (T.map q) ≤ Nat.card R :=
    (Nat.mul_le_mul hkcard (card_le_of_le hT)).trans_eq (card_ker_mul_card_range f)
  have hidx : N.relIndex T=Nat.card (T.map q) := by simpa only [q,QuotientGroup.ker_mk'] using T.relIndex_ker q
  have hsize := N.relIndex_mul_card T
  rw [hidx] at hsize
  have hTcard : Nat.card T ≤ Nat.card (T.map q)*Nat.card N :=
    hsize.symm.le.trans (Nat.mul_le_mul_left _ (card_le_of_le inf_le_left))
  have hind := R.card_mul_index
  rw [show R.index=2^(Group.rank G) from index_exponentTwoLayer_top_of_isPGroup hp] at hind
  have hA := D.card_eq_card_quotient_mul_card_subgroup
  change Nat.card G=Nat.card (Abelianization G)*Nat.card D at hA
  change Nat.card T*2^(Group.rank G) ≤ Nat.card N*Nat.card (Abelianization G)
  apply Nat.le_of_mul_le_mul_right (c := Nat.card D) (hc := Nat.card_pos)
  calc
    _ ≤ (Nat.card (T.map q)*Nat.card N)*2^(Group.rank G)*Nat.card D := by gcongr
    _ = Nat.card N*((Nat.card D*Nat.card (T.map q))*2^(Group.rank G)) := by ring
    _ ≤ Nat.card N*(Nat.card R*2^(Group.rank G)) := by gcongr
    _ = _ := by rw [hind,hA]; ring

/-- With at most one extra abelianization bit, the binary third subgroup has at most
twice the order of the ordinary third subgroup, at every nilpotency class. -/
theorem binary_third_card_le_twice_ordinary_of_small_excess {m : ℕ} {G : FiniteGrp.{0}}
    (hG : Nat.card G=2^m) (hx : (Nat.card (Abelianization G)).log2 ≤ Group.rank G+1) :
    Nat.card (ThirdLayer G) ≤ 2*Nat.card ((⊤ : Subgroup G).lowerCentralSeries 2) := by
  let d := Group.rank G
  let : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
  obtain ⟨_,⟨C⟩⟩ := exists_simsPrescribedChart (IsPGroup.of_card hG)
  obtain ⟨P,W,_,_,_,_,_⟩ := C.exists_outerProfile hG (d := d) rfl (C.weight_le_of_card hG)
  rw [W.card_abelianization,Nat.log2_two_pow] at hx
  have hsmall : P.firstExcess ≤ 1 := by dsimp only [SimsOuterProfile.firstExcess,d]; omega
  have h₂ (j : Fin (P.layout.layerSize 2)) : P.radixExponent 2 j=1 := by
    by_cases h : P.firstExcess=1
    · exact W.radix_one_of_single_firstExcess hG rfl h (by decide : 2 ≤ 2) j
    · have hu := W.second_radix_le_firstExcess_succ hG rfl j
      have hl := P.1.one_le_blocksFun (P.layout.locate 2 j)
      change 1 ≤ P.radixExponent 2 j at hl
      omega
  have hsq (x : G) (hx : x ∈ commutator G) : x^2 ∈ (⊤ : Subgroup G).lowerCentralSeries 2 := by
    let a : simsWeightSubgroup G 2 := ⟨x,hx⟩
    have he := W.two_nsmul_of_unit_radices 1 h₂ (Additive.ofMul (simsWeightStripMap G 2 3 a))
    have hk : a^2 ∈ (simsWeightStripMap G 2 3).ker := by
      change simsWeightStripMap G 2 3 (a^2)=1
      rw [map_pow]
      exact he
    rwa [simsWeightStripMap_ker] at hk
  have he := binary_third_card_mul_rank_le (IsPGroup.of_card hG) hsq
  have hA : Nat.card (Abelianization G) ≤ 2^d*2 := by
    rw [W.card_abelianization,← pow_succ]
    exact Nat.pow_le_pow_right (by decide) hx
  apply Nat.le_of_mul_le_mul_right (c := 2^d) (hc := Nat.two_pow_pos d)
  exact (he.trans (Nat.mul_le_mul_left _ hA)).trans_eq (by ring)

end Erdos1160.Higman

namespace Erdos1160

open Subgroup Higman Higman.CyclicChartAttachment

private theorem three_le_binary_third_height {m s : ℕ} {G : FiniteGrp.{0}} (h : NonabelianMiddleRankFamily m G)
    (hs : Nat.card (ThirdLayer G)=2^s) : 3 ≤ s := by
  have hnc := h.2.2.2.2
  have hprev := h.2.2.1
  by_contra! hsmall
  interval_cases s
  · exact hnc (central_of_nextLayer_card_one hs)
  · exact hprev (Or.inl ⟨hs,hnc⟩)
  · by_cases hc : ThirdLayer G ≤ center G
    · exact hprev (Or.inr (Or.inl ⟨hnc,hc,hs⟩))
    · exact hprev (Or.inr (Or.inr (Or.inr (Or.inl ⟨hs,hc⟩))))

/-- Every unpaid group has an ordinary third subgroup of order at least four.
At small abelianization excess its height also violates the binary small-third rank window. -/
theorem ThinSecondMiddleRankRemainder.ordinary_third_bounds {m : ℕ} {G : FiniteGrp.{0}}
    (h : ThinSecondMiddleRankRemainder m G) (hm : 256 ≤ m) (hG : Nat.card G=2^m) :
    let d := Group.rank G
    let N := (⊤ : Subgroup G).lowerCentralSeries 2
    4 ≤ Nat.card N ∧ ((Nat.card (Abelianization G)).log2 ≤ d+1 →
      ¬ MiddleRankSmallThirdLayerProfile m d ((Nat.card N).log2+1)) := by
  intro d N
  let P := IsPGroup.of_card hG
  obtain ⟨s,hs⟩ := (P.to_subgroup (ThirdLayer G)).exists_card_eq
  obtain ⟨H,hH⟩ := (P.to_subgroup N).exists_card_eq
  have hmid : NonabelianMiddleRankFamily m G := h.1.1.1.1.1.1.1
  have hs' := three_le_binary_third_height hmid hs
  have hbound (hx : (Nat.card (Abelianization G)).log2 ≤ d+1) : s ≤ H+1 := by
    have hc := binary_third_card_le_twice_ordinary_of_small_excess hG hx
    change Nat.card (ThirdLayer G) ≤ 2*Nat.card N at hc
    rw [hs,hH,← pow_succ'] at hc
    exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hc
  constructor
  · have hbot : N≠⊥ := h.1.2.2.1
    have hpos := N.one_lt_card_iff_ne_bot.mpr hbot
    have htwo : 2 ≤ H := by
      by_contra! hsmall
      interval_cases H
      · simp [hH] at hpos
      · by_cases hx : (Nat.card (Abelianization G)).log2 ≤ d+1
        · have := hbound hx
          omega
        · exact h.2 (thirdBreadthRankPaid_of_third_order_two hm hG hH (by dsimp only [d] at hx; omega))
    rw [hH]
    exact Nat.pow_le_pow_right (n := 2) (by decide) htwo
  · intro hx hprofile
    rw [hH,Nat.log2_two_pow] at hprofile
    have hsH := hbound hx
    have hmrank := hmid.2.1
    apply hmid.2.2.2.1
    refine ⟨by omega,by omega,s,by omega,?_,hs⟩
    unfold MiddleRankSmallThirdLayerProfile at *
    rcases hprofile with ⟨hr,hh⟩ | ⟨hr,hh⟩
    · exact Or.inl ⟨hr,by omega⟩
    · exact Or.inr ⟨hr,by omega⟩

/-- The surviving finite family has a third subgroup of order at least four and violates
the transferred binary small-third window whenever its abelianization has at most one extra bit. -/
def OrdinaryThirdAtLeastFourRemainder (m : ℕ) (G : FiniteGrp.{0}) : Prop :=
  let N := (⊤ : Subgroup G).lowerCentralSeries 2
  ThinSecondMiddleRankRemainder m G ∧ 4 ≤ Nat.card N ∧
    ((Nat.card (Abelianization G)).log2 ≤ Group.rank G+1 →
      ¬ MiddleRankSmallThirdLayerProfile m (Group.rank G) ((Nat.card N).log2+1))

/-- The finite seven-allowance hypothesis uses only groups satisfying the actual third-subgroup constraints. -/
theorem powerUpperBound_257_sixteen_of_ordinary_third_at_least_four
    (h : ∀ n, 256 ≤ n → n < 3007000000000 →
      (gWith (OrdinaryThirdAtLeastFourRemainder n) (2^n) : ℝ) ≤ 7*(2:ℝ)^(higmanExponent (n+1)-n)) :
    PowerUpperBound 257 16 := by
  apply powerUpperBound_257_sixteen_of_thin_second
  intro n hn hcut
  apply le_trans _ (h n hn hcut)
  apply (Nat.cast_le (α := ℝ)).mpr (Higman.gWith_le_of_order_cover ?_)
  intro G hG hR
  exact ⟨hR,hR.ordinary_third_bounds hn hG⟩

end Erdos1160

/-- info: 'Erdos1160.powerUpperBound_257_sixteen_of_ordinary_third_at_least_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.powerUpperBound_257_sixteen_of_ordinary_third_at_least_four
