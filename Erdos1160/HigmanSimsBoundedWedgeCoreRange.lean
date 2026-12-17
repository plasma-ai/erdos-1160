module

public import Erdos1160.HigmanSimsBoundedWedgeCoreCost
public import Erdos1160.HigmanSimsWedgeCoreRemainder
import all Erdos1160.HigmanSimsFirstHeightBudget
import all Erdos1160.HigmanSimsShallowLeastCore

/-! # Unrestricted third height on the finite critical exponent rows -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

open Higman

/-- The bounded-complement rank ranges are counted at every third height and nilpotency class. -/
theorem wedgeCoreHeightPaid_of_bounded_range {m : ℕ} {G : FiniteGrp.{0}} (hm : 256≤m)
    (hG : Nat.card G=2^m) (hp : BoundedWedgeCoreRange (Group.rank G) (m-Group.rank G)
      ((Nat.card (Abelianization G)).log2-Group.rank G)) : WedgeCoreHeightPaid m G := by
  classical
  let : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
  let d := Group.rank G
  let z := m-d
  let r := Group.rank (SimsOrdinaryLayer G 1)
  let x := (Nat.card (Abelianization G)).log2-d
  let H := (Nat.card ((⊤ : Subgroup G).lowerCentralSeries 2)).log2
  let u := wedgeCoreCap r
  let T := if (⊤ : Subgroup G).lowerCentralSeries 3=⊥ then 0 else H^2/2
  let K := min (z*H) (min (r*H+T) ((z-x)^2/2))
  let b := max ((H+u-1)/u) (if x=0 ∧ 2≤H then 2 else 0)
  obtain ⟨S,⟨C⟩⟩ := exists_simsPrescribedChart (IsPGroup.of_card hG)
  obtain ⟨P,W,_,hsecond,_⟩ := C.exists_frattiniParityProfile S hG (d := d) rfl (C.weight_le_of_card hG)
  have hc : 3≤m := by omega
  have hsplit := first_excess_split (P := P) hc
  have hdz : d+z=m := Nat.add_sub_of_le (by omega)
  have hRH : r+H≤z := by
    have hr : r=P.layout.layerSize 2 := S.second_rank.symm.trans hsecond
    dsimp only [H]
    rw [hr,W.card_ordinary_third hG hc,Nat.log2_two_pow]
    have hh := layerSize_le_height P 2
    omega
  have hu : 0<u := by dsimp [u,wedgeCoreCap]; omega
  have hdiv := Nat.mod_add_div (H+u-1) u
  have hmod := Nat.mod_lt (H+u-1) hu
  have hb : H≤u*b := by
    have hceil : H≤u*((H+u-1)/u) := by omega
    exact hceil.trans (Nat.mul_le_mul_left u (le_max_left ..))
  exact ⟨hp.1,bounded_wedge_core_cost hm hdz hp hRH (show K≤z*H from min_le_left ..) hb⟩

/-- At exponents 256 through 331 the upper critical rank band retains at most three
excess abelianization bits, with two or one bits in the indicated subranges. -/
theorem WedgeCoreHeightRemainder.first_excess_le_of_small_exponent {m : ℕ} {G : FiniteGrp.{0}}
    (h : WedgeCoreHeightRemainder m G) (hm : 256≤m) (hmax : m≤331) (hG : Nat.card G=2^m)
    (hrank : 5*(m-Group.rank G)≤3*Group.rank G) :
    let d := Group.rank G
    let z := m-d
    let x := (Nat.card (Abelianization G)).log2-d
    x≤3 ∧ ((2*z≤d ∨ z≤89) → x≤2) ∧ (z≤79 → x≤1) := by
  intro d z x
  have hcut : ¬ BoundedWedgeCoreRange d z x := fun hp =>
    h.2 (wedgeCoreHeightPaid_of_bounded_range hm hG hp)
  unfold BoundedWedgeCoreRange at hcut
  dsimp only [z,d] at *
  omega

end Erdos1160

/-- info: 'Erdos1160.WedgeCoreHeightRemainder.first_excess_le_of_small_exponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.WedgeCoreHeightRemainder.first_excess_le_of_small_exponent
