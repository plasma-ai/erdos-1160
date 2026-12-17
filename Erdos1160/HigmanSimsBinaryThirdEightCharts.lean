module

public import Erdos1160.HigmanSimsBinaryThirdEightRows
public import Erdos1160.HigmanSimsThirdEightCharts
public import Erdos1160.HigmanSimsThirdAtLeastEight
import Erdos1160.HigmanSimsThirdEightCosts
import all Erdos1160.HigmanSimsFirstHeightBudget
import all Erdos1160.HigmanSimsShallowLeastCore
import all Erdos1160.HigmanSimsBreadthCutoff
import all Erdos1160.HigmanSimsCoreAdjointOne

/-! # The zero-excess case of ordinary third order eight -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- Breadth one permits only the third weight, and its binary commutator image then has dimension at most one. -/
theorem SimsOuterProfile.Witness.two_le_totalBreadth_of_binary_third {m d c : ℕ} {P : SimsOuterProfile m d c}
    {G : FiniteGrp.{0}} [Group.IsNilpotent G] (W : P.Witness G) (hc : 3≤c)
    (h₁ : ∀ j, P.radixExponent 1 j=1) (ht : 2≤P.tailHeight) : 2≤P.totalBreadth := by
  by_contra! hB
  have hi : 2 ∈ Finset.Ico 2 c := Finset.mem_Ico.mpr ⟨le_rfl,by omega⟩
  have hb : P.breadth 2 ≤ P.totalBreadth := Finset.single_le_sum (f := P.breadth) (fun _ _ => Nat.zero_le _) hi
  have hthree := W.third_height_le_one_of_second_breadth h₁ (by omega)
  have hrest : (∑ i ∈ Finset.Icc 4 c, P.height i)=0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hlo := (Finset.mem_Icc.mp hi).1
    let : IsEmpty (Fin (P.layout.layerSize i)) := ⟨fun j => by
      have h := W.weight_le_two_add_totalBreadth (P.layout.locate i j)
      rw [P.layout.locate_weight] at h
      omega⟩
    exact Finset.sum_of_isEmpty _
  have h := split_heights (h := P.height) hc
  change P.tailHeight=P.height 3+∑ i ∈ Finset.Icc 4 c, P.height i at h
  omega

/-- Every binary-first middle-rank group with ordinary third subgroup of order eight fits
the rank-sensitive raw profile or the existing eight-wedge profile. -/
theorem rankLog_or_eightWedge_of_binary_third_eight {m : ℕ} {G : FiniteGrp.{0}} (hm : 256≤m)
    (hG : Nat.card G=2^m) (hmid : NonabelianMiddleRankFamily m G)
    (hx : (Nat.card (Abelianization G)).log2≤Group.rank G)
    (hN : Nat.card ((⊤ : Subgroup G).lowerCentralSeries 2)=8) :
    HasSimsRankLogProfile m G ∨ HasSimsEightWedgeProfile m G := by
  let : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
  let d := Group.rank G
  let z := m-d
  obtain ⟨S,⟨C⟩⟩ := exists_simsPrescribedChart (IsPGroup.of_card hG)
  obtain ⟨P,W,hs,h₂,hspan⟩ := C.exists_frattiniParityProfile S hG (d := d) rfl (C.weight_le_of_card hG)
  let s := P.coreSize
  let r := P.layout.layerSize 2
  let D := d.choose 2
  have hc : 3≤m := by omega
  have hH : P.tailHeight=3 := Nat.pow_right_injective (by decide : 1<2) ((W.card_ordinary_third hG hc).symm.trans hN)
  have h₁ : ∀ j, P.radixExponent 1 j=1 := by
    intro j
    rw [W.card_abelianization,Nat.log2_two_pow] at hx
    have hpos (i : Fin (P.layout.layerSize 1)) : 1≤P.radixExponent 1 i := P.1.one_le_blocksFun _
    by_contra hn
    have hu := Finset.sum_lt_sum (s := Finset.univ) (g := P.radixExponent 1) (f := fun _ => 1)
      (fun i _ => hpos i) ⟨j,Finset.mem_univ j,lt_of_le_of_ne (hpos j) (Ne.symm hn)⟩
    have hgt : d<P.height 1 := by
      change d < ∑ i, P.radixExponent 1 i
      simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
        P.2.1.property,Nat.cast_id] using hu
    exact (not_lt_of_ge hx) hgt
  have h1 : P.height 1=d := by
    change (∑ j, P.radixExponent 1 j)=d
    simp [h₁,P.2.1.property]
  have h0 : P.firstExcess=0 := by change P.height 1-d=0; rw [h1,Nat.sub_self]
  have heq : P.height 2=r := by change (∑ j, P.radixExponent 2 j)=r; simp [W.second_radix_one_of_binaryFirst h₁,r]
  have hsplit := first_excess_split (P := P) hc
  rw [hH,h0,heq] at hsplit
  have hdz : d+z=m := Nat.add_sub_of_le (by omega)
  have hrz : r+3=z := by dsimp only [z]; omega
  let : Module.Finite (ZMod 2) (OrdinaryLeadingSpace G) := Module.Finite.of_basis S.basis
  have hflag := S.isFlag.length_le_rank_add_one
  rw [Module.finrank_eq_card_basis S.basis,Fintype.card_fin,h₂,← hs] at hflag
  change s≤r+1 at hflag
  have hsd : s≤d := Nat.le_of_lt_succ P.2.2.1.isLt
  have hband : m≤2*d ∧ 5*d≤4*m := by
    by_contra hn
    apply hmid.2.2.2.1
    have hmiddle := hmid.2.1
    have he := binary_third_eq_ordinary_of_minimal_abelianization hG hx
    refine ⟨by dsimp [d] at *; omega,by dsimp [d] at *; omega,3,by decide,Or.inl ⟨?_,by omega⟩,?_⟩
    · change 2*d≤m ∨ 4*m≤5*d; omega
    · change Nat.card (CyclicChartAttachment.ThirdLayer G)=8
      rw [he]; exact hN
  have hB := W.two_le_totalBreadth_of_binary_third hc h₁ (by omega)
  have hh := simsHigherHeightPairs_le_half P.height m
  change P.higherPairs≤P.tailHeight^2/2 at hh
  rw [hH] at hh
  change P.higherPairs≤4 at hh
  have hraw := W.totalExponent_add_firstExcess_le hc
  rw [hH,h0] at hraw
  change P.totalExponent+0*D+r^2+(d-s).choose 2*P.totalBreadth ≤ z*D+d*z+s*(r*3+P.higherPairs)+3^2 at hraw
  have he : P.totalExponent+r^2+2*(d-s).choose 2 ≤ z*D+d*z+s*(3*r+4)+9 := by
    nlinarith only [hraw,Nat.mul_le_mul_left ((d-s).choose 2) hB,Nat.mul_le_mul_left s hh]
  obtain ⟨_,hcost⟩ := W.third_eight_costs hc hH hflag
  rw [h0,Nat.zero_add] at hcost
  rcases binary_third_eight_row_cover hm hdz hrz hsd hband he hcost with h | ⟨hs',hg,hp⟩
  · exact Or.inl ⟨⟨d,by omega⟩,⟨⟨m,by omega⟩,hc⟩,P,Or.inl ⟨⟨W⟩,h⟩⟩
  · exact Or.inr ⟨⟨d,by omega⟩,⟨⟨m,by omega⟩,hc⟩,P,W,hspan 8 hs' hg,hp⟩

end Erdos1160.Higman
