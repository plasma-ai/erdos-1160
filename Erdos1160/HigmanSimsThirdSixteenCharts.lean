module

public import Erdos1160.HigmanSimsThirdSixteenRows
public import Erdos1160.HigmanSimsThirdHeightCosts
public import Erdos1160.HigmanSimsBinaryThirdEightCharts
import all Erdos1160.HigmanSimsFirstHeightBudget
import all Erdos1160.HigmanSimsShallowLeastCore
import Erdos1160.HigmanSimsSingleFirstExcess

/-! # Count every ordinary third subgroup of order sixteen -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- At zero first-layer excess every ordinary first-layer radix is binary. -/
theorem SimsOuterProfile.binaryFirst_of_zero_firstExcess {m d c : ℕ} (P : SimsOuterProfile m d c)
    (hx : P.firstExcess=0) (j : Fin (P.layout.layerSize 1)) : P.radixExponent 1 j=1 := by
  have hpos (i : Fin (P.layout.layerSize 1)) : 1≤P.radixExponent 1 i := P.1.one_le_blocksFun _
  by_contra hn
  have hu := Finset.sum_lt_sum (s := Finset.univ) (g := P.radixExponent 1) (f := fun _ => 1)
    (fun i _ => hpos i) ⟨j,Finset.mem_univ j,lt_of_le_of_ne (hpos j) (Ne.symm hn)⟩
  have hgt : d<P.height 1 := by
    change d < ∑ i, P.radixExponent 1 i
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
      P.2.1.property,Nat.cast_id] using hu
  change P.height 1-d=0 at hx
  omega

/-- The subset and eight-wedge charts cover every group whose ordinary third subgroup has order sixteen. -/
theorem subsetLog_or_eightWedge_of_third_sixteen {m : ℕ} {G : FiniteGrp.{0}} (hm : 256≤m)
    (hG : Nat.card G=2^m) (hN : Nat.card ((⊤ : Subgroup G).lowerCentralSeries 2)=16) :
    HasSimsSubsetLogProfile m G ∨ HasSimsEightWedgeProfile m G := by
  let : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
  let d := Group.rank G
  let z := m-d
  obtain ⟨S,⟨C⟩⟩ := exists_simsPrescribedChart (IsPGroup.of_card hG)
  obtain ⟨P,W,hs,h₂,hspan⟩ := C.exists_frattiniParityProfile S hG (d := d) rfl (C.weight_le_of_card hG)
  let s := P.coreSize
  let r := P.layout.layerSize 2
  let x := P.firstExcess
  let D := d.choose 2
  have hc : 3≤m := by omega
  have hH : P.tailHeight=4 := Nat.pow_right_injective (by decide : 1<2) ((W.card_ordinary_third hG hc).symm.trans hN)
  have hsplit := first_excess_split (P := P) hc
  rw [hH] at hsplit
  change d+x+P.height 2+4=m at hsplit
  have hdz : d+z=m := Nat.add_sub_of_le (by omega)
  have hr : r≤P.height 2 := layerSize_le_height P 2
  have hrz : r+4≤z := by dsimp only [z]; omega
  have horder (hx : x≤1) : r+4+x=z := by
    have hu : ∀ j, P.radixExponent 2 j=1 := by
      by_cases he : x=0
      · exact W.second_radix_one_of_binaryFirst (P.binaryFirst_of_zero_firstExcess he)
      · exact W.radix_one_of_single_firstExcess hG rfl (show x=1 by omega) le_rfl
    have hh : P.height 2=r := by change (∑ j, P.radixExponent 2 j)=r; simp [hu,r]
    omega
  have hb : 1≤P.totalBreadth := by
    have hh := Finset.sum_le_sum (fun i (hi : i ∈ Finset.Ico 2 m) => W.successor_le_breadth hi)
    rw [← Finset.mul_sum,Finset.sum_Ico_add'] at hh
    change (∑ i ∈ Finset.Ico (2+1) (m+1),P.height i) ≤ s*P.totalBreadth at hh
    rw [Finset.Ico_add_one_right_eq_Icc] at hh
    change P.tailHeight ≤ s*P.totalBreadth at hh
    by_contra! hn
    rw [show P.totalBreadth=0 by omega,Nat.mul_zero,hH] at hh
    omega
  have hbinary (hx : x=0) : 2≤P.totalBreadth :=
    W.two_le_totalBreadth_of_binary_third hc (P.binaryFirst_of_zero_firstExcess hx) (by omega)
  let : Module.Finite (ZMod 2) (OrdinaryLeadingSpace G) := Module.Finite.of_basis S.basis
  have hflag := S.isFlag.length_le_rank_add_one
  rw [Module.finrank_eq_card_basis S.basis,Fintype.card_fin,h₂,← hs] at hflag
  change s≤r+1 at hflag
  have hsd : s≤d := Nat.le_of_lt_succ P.2.2.1.isLt
  have hf := simsHigherHeightPairs_le_half P.height m
  change P.higherPairs≤P.tailHeight^2/2 at hf
  rw [hH] at hf
  change P.higherPairs≤8 at hf
  obtain ⟨hraw,hcost⟩ := W.third_height_costs hc hflag
  rw [hH] at hraw hcost
  let E := simsPowerArrayExponent P.layout P.radixExponent m+
    (W.decomposableBracketExponent (s-2)+2*8*d*(s-2)+(P.height 2-r)*(D-r))
  change P.totalExponent+x*D+r^2+(d-s).choose 2*P.totalBreadth ≤ z*D+d*z+s*(r*4+P.higherPairs)+4^2 at hraw
  change E+(x+(s-2))*D ≤ z*D+d*z+r^2+18*d*(s-2)+s*(r*4+P.higherPairs)+4^2 at hcost
  have hsmall : s*(r*4+P.higherPairs)≤s*(4*r+8) := Nat.mul_le_mul_left s (by rw [Nat.mul_comm r 4]; omega)
  have hraw' : P.totalExponent+x*D+r^2+(d-s).choose 2*P.totalBreadth ≤ z*D+d*z+s*(4*r+8)+16 :=
    hraw.trans (Nat.add_le_add_right (Nat.add_le_add_left hsmall _) _)
  have hcost' : E+(x+(s-2))*D ≤ z*D+d*z+r^2+18*d*(s-2)+s*(4*r+8)+16 :=
    hcost.trans (Nat.add_le_add_right (Nat.add_le_add_left hsmall _) _)
  rcases third_sixteen_row_cover hm hdz hrz hsd hflag horder hb hbinary hraw' hcost' with h | ⟨hs',hg,hp⟩
  · exact Or.inl ⟨⟨d,by omega⟩,⟨⟨m,by omega⟩,hc⟩,P,Or.inl ⟨⟨W⟩,h⟩⟩
  · exact Or.inr ⟨⟨d,by omega⟩,⟨⟨m,by omega⟩,hc⟩,P,W,hspan 8 hs' hg,hp⟩

end Erdos1160.Higman
