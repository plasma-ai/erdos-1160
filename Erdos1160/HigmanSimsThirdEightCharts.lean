module

public import Erdos1160.HigmanSimsThirdEightBudget
public import Erdos1160.HigmanSimsEightWedgeUnion
import Erdos1160.HigmanSimsThirdEightRows
import all Erdos1160.HigmanSimsFirstHeightBudget
import Erdos1160.HigmanSimsThirdEightCosts
import Erdos1160.HigmanSimsSingleFirstExcess
import all Erdos1160.HigmanSimsThirdBreadthRank
import all Erdos1160.HigmanSimsShallowLeastCore

/-! # Eight-wedge row codes for a third subgroup of order eight -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

variable {m d c : ℕ} {P : SimsOuterProfile m d c} {G : FiniteGrp.{0}}

/-- Every positive-excess chart of ordinary height three is counted at every rank.
The small-core branch uses the forced positive breadth. The other branch stores eight wedges. -/
theorem log_or_eightWedge_of_third_eight {m : ℕ} {G : FiniteGrp.{0}} (hm : 256 ≤ m) (hG : Nat.card G=2^m)
    (hx : Group.rank G+1≤(Nat.card (Abelianization G)).log2)
    (hN : Nat.card ((⊤ : Subgroup G).lowerCentralSeries 2)=8) :
    HasSimsLogProfile m G ∨ HasSimsEightWedgeProfile m G := by
  let : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
  let d := Group.rank G
  let z := m-d
  obtain ⟨S,⟨C⟩⟩ := exists_simsPrescribedChart (IsPGroup.of_card hG)
  obtain ⟨P,W,hs,h₂,hspan⟩ := C.exists_frattiniParityProfile S hG (d := d) rfl (C.weight_le_of_card hG)
  let s := P.coreSize
  let r := P.layout.layerSize 2
  let D := d.choose 2
  let q := s-2
  have hc : 3 ≤ m := by omega
  have hH : P.tailHeight=3 := Nat.pow_right_injective (by decide : 1<2) ((W.card_ordinary_third hG hc).symm.trans hN)
  let x := P.firstExcess
  have hx' : 1≤x := by
    rw [W.card_abelianization,Nat.log2_two_pow] at hx
    change 1≤P.height 1-d
    dsimp only [d] at *
    omega
  have hsplit := first_excess_split (P := P) hc
  rw [hH] at hsplit
  change d+x+P.height 2+3=m at hsplit
  have hrh : r≤P.height 2 := layerSize_le_height P 2
  have hdz : d+z=m := Nat.add_sub_of_le (by omega)
  have hrz : r+4≤z := by dsimp only [z]; omega
  let : Module.Finite (ZMod 2) (OrdinaryLeadingSpace G) := Module.Finite.of_basis S.basis
  have hflag := S.isFlag.length_le_rank_add_one
  rw [Module.finrank_eq_card_basis S.basis,Fintype.card_fin,h₂,← hs] at hflag
  change s≤r+1 at hflag
  have hsd : s≤d := Nat.le_of_lt_succ P.2.2.1.isLt
  obtain ⟨hraw,hcost⟩ := W.third_eight_costs hc hH hflag
  have hsingle (he : x=1) : r+4=z := by
    have hu := fun j => W.radix_one_of_single_firstExcess hG rfl he (by decide : 2≤2) j
    have heq : P.height 2=r := by change (∑ j, P.radixExponent 2 j)=r; simp [hu,r]
    omega
  have hmR : (256:ℝ) ≤ m := by exact_mod_cast hm
  have hbase (he : P.totalExponent+2*D ≤ z*D+d*z+m) : (P.totalExponent:ℝ) ≤ simsLogProfileBudget m := by
    have hR := (Nat.cast_le (α := ℝ)).mpr he
    dsimp only [D] at hR
    push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_choose_two] at hR
    apply two_excess_base_with_linear (z := (z:ℝ)) (d := (d:ℝ)) hmR (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (by exact_mod_cast hdz)
    linarith only [hR]
  rcases third_eight_row_cover hm hdz hrz hx' hsd hflag hsingle hraw hcost hbase with hr | ⟨hs',hg,hp⟩
  · exact Or.inl ⟨⟨d,by omega⟩,⟨⟨m,by omega⟩,hc⟩,P,Or.inl ⟨⟨W⟩,hr⟩⟩
  · exact Or.inr ⟨⟨d,by omega⟩,⟨⟨m,by omega⟩,hc⟩,P,W,hspan 8 hs' hg,hp⟩

end Erdos1160.Higman
