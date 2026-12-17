module

public import Erdos1160.HigmanSimsUnrestrictedEightWedgeCost
public import Erdos1160.HigmanSimsVariableHeightRemainder
import all Erdos1160.HigmanSimsFirstHeightBudget
import all Erdos1160.HigmanSimsThirdBreadthRank
import all Erdos1160.HigmanSimsShallowLeastCore

/-! # The size of the least core after counting both leading wedge families -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

private theorem core_le_wedgeCap {s r : ℕ} (hflag : s≤r+1)
    (h₈ : ¬ (12≤s ∧ r+49≤9*(s-1))) (hw : ¬ (96≤s ∧ r+4≤(s-1).choose 2)) :
    s≤wedgeCoreCap r := by
  refine le_min hflag (le_min (by omega) ?_)
  by_cases hs : s≤95
  · exact hs.trans (le_max_left ..)
  have hc : (s-1).choose 2≤r+3 := by omega
  have he := Nat.choose_succ_right_eq (s-1) 1
  rw [Nat.choose_one_right] at he
  change (s-1).choose 2*2=(s-1)*(s-1-1) at he
  have hsub : s-1-1=s-2 := by omega
  rw [hsub] at he
  have hh := Nat.mul_le_mul_right (s-2) (show s-2≤s-1 by omega)
  have hroot := Nat.le_sqrt'.mpr (show (s-2)^2≤2*(r+3) by nlinarith only [hc,he,hh])
  exact (show s≤2+Nat.sqrt (2*(r+3)) by omega).trans (le_max_right ..)

open Classical in
/-- The two bounds on the core also bound the number of occupied adjoint images needed
to reach the third subgroup. Central third subgroups have no higher-pair digits. -/
def WedgeCoreHeightPaid (m : ℕ) (G : FiniteGrp.{0}) : Prop :=
  let d := Group.rank G
  let z := m-d
  let r := Group.rank (SimsOrdinaryLayer G 1)
  let H := (Nat.card ((⊤ : Subgroup G).lowerCentralSeries 2)).log2
  let x := (Nat.card (Abelianization G)).log2-d
  let u := wedgeCoreCap r
  let T := if (⊤ : Subgroup G).lowerCentralSeries 3=⊥ then 0 else H^2/2
  let K := min (z*H) (min (r*H+T) ((z-x)^2/2))
  let b := max ((H+u-1)/u) (if x=0 ∧ 2≤H then 2 else 0)
  5*z≤3*d ∧ 2*d.choose 2+u*K+H^2 ≤ m+x*d.choose 2+r^2+(d-u).choose 2*b

/-- Every paid group uses the raw or eight-wedge census, at arbitrary ordinary third height. -/
theorem log_or_eightWedge_of_wedge_core_height {m : ℕ} {G : FiniteGrp.{0}}
    (hm : 256≤m) (hG : Nat.card G=2^m) (hp : WedgeCoreHeightPaid m G) :
    HasSimsLogProfile m G ∨ HasSimsEightWedgeProfile m G := by
  classical
  let : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
  let d := Group.rank G
  let z := m-d
  obtain ⟨S,⟨C⟩⟩ := exists_simsPrescribedChart (IsPGroup.of_card hG)
  obtain ⟨P,W,hcore,hsecond,hspan⟩ := C.exists_frattiniParityProfile S hG (d := d) rfl (C.weight_le_of_card hG)
  let s := P.coreSize
  let r := P.layout.layerSize 2
  let x := P.firstExcess
  let H := P.tailHeight
  let D := d.choose 2
  let T := P.higherPairs
  let B := P.totalBreadth
  let u := wedgeCoreCap r
  have hc : 3≤m := by omega
  have hr := S.second_rank.symm.trans hsecond
  unfold WedgeCoreHeightPaid at hp
  rw [hr,W.card_ordinary_third hG hc,W.card_abelianization,Nat.log2_two_pow,Nat.log2_two_pow] at hp
  let T' := if (⊤ : Subgroup G).lowerCentralSeries 3=⊥ then 0 else H^2/2
  let K := min (z*H) (min (r*H+T') ((z-x)^2/2))
  let b := max ((H+u-1)/u) (if x=0 ∧ 2≤H then 2 else 0)
  change 5*z≤3*d ∧ 2*D+u*K+H^2 ≤ m+x*D+r^2+(d-u).choose 2*b at hp
  let : Module.Finite (ZMod 2) (OrdinaryLeadingSpace G) := Module.Finite.of_basis S.basis
  have hflag := S.isFlag.length_le_rank_add_one
  rw [Module.finrank_eq_card_basis S.basis,Fintype.card_fin,hsecond,← hcore] at hflag
  change s≤r+1 at hflag
  have hsplit := first_excess_split (P := P) hc
  change d+x+P.height 2+H=m at hsplit
  have hdz : d+z=m := Nat.add_sub_of_le (by omega)
  have hh : r≤P.height 2 := layerSize_le_height P 2
  have hRH : r+H≤z-x := by omega
  have hT := simsHigherHeightPairs_le_half P.height m
  change T≤H^2/2 at hT
  have hT2 : 2*T≤H^2 := by omega
  have hKz : 2*(r*H+T)≤(z-x)^2 := by
    nlinarith only [Nat.pow_le_pow_left hRH 2,hT2,Nat.zero_le (r^2)]
  have toLog (E : ℕ) (h : E+2*D≤z*D+d*z+m) : (E:ℝ)≤simsLogProfileBudget m := by
    have he := (Nat.cast_le (α := ℝ)).mpr h
    dsimp only [D] at he
    push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_choose_two] at he
    apply two_excess_base_with_linear (z := (z:ℝ)) (d := (d:ℝ)) (by exact_mod_cast hm)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by exact_mod_cast hdz)
    linarith only [he]
  by_cases hw : 96≤s ∧ r+4≤(s-1).choose 2
  · exact Or.inl ⟨⟨d,by omega⟩,⟨⟨m,by omega⟩,hc⟩,P,Or.inr ⟨W,Or.inr
      ⟨S,hcore,hsecond,hw.1,hw.2,Or.inl hp.1⟩⟩⟩
  obtain ⟨hraw,hcost⟩ := W.third_height_costs hc hflag
  by_cases h₈ : 12≤s ∧ r+49≤9*(s-1)
  · let E := simsPowerArrayExponent P.layout P.radixExponent m+
      (W.decomposableBracketExponent (s-2)+2*8*d*(s-2)+(P.height 2-r)*(D-r))
    change E+(x+(s-2))*D ≤ z*D+d*z+r^2+18*d*(s-2)+s*(r*H+T)+H^2 at hcost
    have he := unrestricted_eight_wedge_cost hm hdz hp.1 h₈.1 (show r+H≤z by omega)
      (hKz.trans (Nat.pow_le_pow_left (Nat.sub_le z x) 2)) hcost
    exact Or.inr ⟨⟨d,by omega⟩,⟨⟨m,by omega⟩,hc⟩,P,W,hspan 8 (by change 3≤s; omega) h₈.2,
      toLog E (he.trans (Nat.le_add_right ..))⟩
  have hsu : s≤u := core_le_wedgeCap hflag h₈ hw
  have hu : 0<u := by dsimp [u,wedgeCoreCap]; omega
  have hK : r*H+T≤K := by
    refine le_min (height_pair_bounds (P := P) hc).2.2 (le_min ?_ (by omega))
    change r*H+T≤r*H+T'
    apply Nat.add_le_add_left
    dsimp only [T']
    split_ifs with hfour
    · exact (W.higherPairs_zero_of_class_three hG hc hfour).le
    · exact hT
  have hHB : H≤u*B := by
    have hh := Finset.sum_le_sum (fun i (hi : i ∈ Finset.Ico 2 m) => W.successor_le_breadth hi)
    rw [← Finset.mul_sum,Finset.sum_Ico_add'] at hh
    change (∑ i ∈ Finset.Ico (2+1) (m+1),P.height i)≤s*B at hh
    rw [Finset.Ico_add_one_right_eq_Icc] at hh
    exact hh.trans (Nat.mul_le_mul_right B hsu)
  have hb : b≤B := by
    apply max_le
    · apply Nat.le_of_lt_succ
      apply (Nat.div_lt_iff_lt_mul hu).mpr
      rw [Nat.succ_mul,Nat.mul_comm B u]
      omega
    · split_ifs with hbin
      · exact W.two_le_totalBreadth_of_binary_third hc (P.binaryFirst_of_zero_firstExcess hbin.1) hbin.2
      · exact Nat.zero_le _
  have hQ := Nat.mul_le_mul (Nat.choose_le_choose 2 (Nat.sub_le_sub_left hsu d)) hb
  change (d-u).choose 2*b≤(d-s).choose 2*B at hQ
  change P.totalExponent+x*D+r^2+(d-s).choose 2*B≤z*D+d*z+s*(r*H+T)+H^2 at hraw
  have hmix := Nat.mul_le_mul hsu hK
  exact Or.inl ⟨⟨d,by omega⟩,⟨⟨m,by omega⟩,hc⟩,P,Or.inl ⟨⟨W⟩,toLog P.totalExponent (by omega)⟩⟩

end Erdos1160.Higman
