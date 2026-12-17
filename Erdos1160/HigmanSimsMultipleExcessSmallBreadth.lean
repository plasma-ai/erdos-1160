module

public import Erdos1160.HigmanSimsSingleExcessBreadthBudget
import all Erdos1160.HigmanSimsSingleExcessBreadthBudget
import all Erdos1160.HigmanSimsFirstHeightBudget

/-! # Small positive breadth with at least two extra abelianization bits -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

private theorem multipleExcess_smallBreadth_cost {d z s r H T B : ℕ}
    (hz : 1000000000000 ≤ z) (hd : 199*z ≤ 100*d) (hB : 1 ≤ B) (hB' : B ≤ 36)
    (htri : s ≤ 95 ∨ ¬ r+4 ≤ (s-1).choose 2) (horder : r+H ≤ z)
    (hheight : H ≤ s*B) (hT : 2*T ≤ H^2) :
    s*(r*H+T)+H^2+4*z^2 ≤ 2*d.choose 2+r^2+(d-s).choose 2*B := by
  have hs := simsCore_sq_le_three_mul_of_triangular_complement (by omega : 3072 ≤ z) (by omega : r≤z) htri
  have hsmall : 500000*s ≤ z := by
    by_cases h : s ≤ 1500000
    · omega
    · have hmul := Nat.mul_le_mul_right s (by omega : 1500000 ≤ s)
      nlinarith only [hs,hmul]
  have hsquare : 10000*s^2 ≤ 20000*r+z := by
    rcases htri with hlo | hgap
    · have hsq := Nat.pow_le_pow_left hlo 2
      norm_num at hsq
      omega
    · by_cases hpos : 1 ≤ s
      · have hh : (s-1).choose 2 ≤ r+3 := by omega
        have hR := (Nat.cast_le (α := ℝ)).mpr hh
        rw [Nat.cast_choose_two,Nat.cast_sub hpos] at hR
        push_cast at hR
        have hbound : s^2 ≤ 2*r+3*s+4 := by
          exact_mod_cast (show (s:ℝ)^2 ≤ 2*r+3*s+4 by nlinarith only [hR])
        omega
      · simp only [show s=0 by omega,zero_pow (by decide : 2 ≠ 0),Nat.mul_zero,Nat.zero_le]
  have hH : 10000*H ≤ z := by
    have hle := Nat.mul_le_mul_left s hB'
    omega
  have hrH : r*H+T ≤ (r+H)*H := by nlinarith only [hT,Nat.zero_le T]
  have hcost : s*(r*H+T) ≤ B*(s^2*(r+H)) := by
    nlinarith only [Nat.mul_le_mul_left s hrH,Nat.mul_le_mul_left (s*(r+H)) hheight]
  have hsprice : 10000*(s^2*(r+H)) ≤ 20000*r^2+4*z^2 := by
    nlinarith only [Nat.mul_le_mul_right (r+H) hsquare,Nat.mul_le_mul_left r hH,
      Nat.mul_le_mul_right z (by omega : r ≤ z),Nat.mul_le_mul_left z horder,Nat.zero_le (z^2)]
  have hHsq : 10000*H^2 ≤ z^2 := by
    nlinarith only [Nat.mul_le_mul_right H hH,Nat.mul_le_mul_left z (by omega : H ≤ z)]
  have hQ := singleExcess_outsidePairs hz hd hsmall
  have hD := hQ.trans (Nat.mul_le_mul_left _ (Nat.choose_le_choose 2 (Nat.sub_le d s)))
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hB
  have hsq := Nat.pow_le_pow_left (by omega : r≤z) 2
  nlinarith only [hcost,Nat.mul_le_mul_left (1+b) hsprice,hHsq,hD,
    Nat.mul_le_mul_right (1+b) hQ,hsq,Nat.mul_le_mul_left b hsq,
    Nat.mul_le_mul_right (z^2) hB',Nat.zero_le (z^2)]

variable {m d c : ℕ} {P : SimsOuterProfile m d c} {G : Type} [Group G] [Finite G]
  [Group.IsNilpotent G] (W : P.Witness G)

include W in
/-- At least two excess bits pay for every small positive breadth in the central rank band. -/
theorem SimsOuterProfile.Witness.firstHeightWindow_of_multipleExcess_smallBreadth
    (hx : 2 ≤ P.firstExcess) (hc : 3 ≤ c) (hz : 1000000000000 ≤ m-d)
    (hlo : 199*(m-d) ≤ 100*d) (hhi : 10*d ≤ 21*(m-d))
    (hB : 1 ≤ P.totalBreadth) (hB' : P.totalBreadth ≤ 36)
    (htri : P.coreSize ≤ 95 ∨ ¬ P.layout.layerSize 2+4 ≤ (P.coreSize-1).choose 2) :
    SimsFirstHeightWindow P := by
  let z := m-d
  let H := P.tailHeight
  let r := P.layout.layerSize 2
  let D := d.choose 2
  have hsplit := first_excess_split (P := P) hc
  have hr : r ≤ P.height 2 := layerSize_le_height P 2
  have horder : r+H ≤ z := by dsimp only [z,H]; omega
  have hheight : H ≤ P.coreSize*P.totalBreadth := by
    have h := Finset.sum_le_sum (s := Finset.Ico 2 c) (fun i hi => W.successor_le_breadth (i := i) hi)
    rw [← Finset.mul_sum,Finset.sum_Ico_add'] at h
    simpa only [H,SimsOuterProfile.tailHeight,SimsOuterProfile.totalBreadth,Nat.reduceAdd,
      Finset.Ico_add_one_right_eq_Icc] using h
  have hT := (Nat.le_div_iff_mul_le (by decide : 0<2)).mp (simsHigherHeightPairs_le_half P.height c)
  change P.higherPairs*2 ≤ H^2 at hT
  have hcost := multipleExcess_smallBreadth_cost hz hlo hB hB' htri horder hheight
    (show 2*P.higherPairs ≤ H^2 by omega)
  have hcredit := Nat.mul_le_mul_right D hx
  refine ⟨hc,by omega,by omega,hhi,?_⟩
  dsimp only
  change _ ≤ P.firstExcess*D+r^2+_
  exact hcost.trans (Nat.add_le_add_right (Nat.add_le_add_right hcredit _) _)

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.SimsOuterProfile.Witness.firstHeightWindow_of_multipleExcess_smallBreadth' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.SimsOuterProfile.Witness.firstHeightWindow_of_multipleExcess_smallBreadth
