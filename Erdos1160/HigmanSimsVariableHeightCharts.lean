module

public import Erdos1160.HigmanSimsVariableHeightLedger
public import Erdos1160.HigmanSimsVariableHeightBudget
public import Erdos1160.HigmanSimsThirdAtLeastThirtyTwo
import all Erdos1160.HigmanSimsFirstHeightBudget
import all Erdos1160.HigmanSimsShallowLeastCore
import Erdos1160.HigmanSimsOffCriticalBinary
import Erdos1160.HigmanSimsSingleFirstExcess

/-! # Variable ordinary third height at every generating rank -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- A third subgroup of logarithmic order at most one quarter of the square root of the
order complement is counted at every rank once the complement reaches 3072. -/
theorem hasSimsSubsetLogProfile_of_variable_third_height {m : ℕ} {G : FiniteGrp.{0}}
    (hG : Nat.card G=2^m) (hz : 3072≤m-Group.rank G)
    (ht : 2≤(Nat.card ((⊤ : Subgroup G).lowerCentralSeries 2)).log2)
    (hsize : 16*((Nat.card ((⊤ : Subgroup G).lowerCentralSeries 2)).log2)^2≤m-Group.rank G) :
    HasSimsSubsetLogProfile m G := by
  let : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
  let d := Group.rank G
  let z := m-d
  change 3072≤z at hz
  change _≤z at hsize
  obtain ⟨S,⟨C⟩⟩ := exists_simsPrescribedChart (IsPGroup.of_card hG)
  obtain ⟨P,W,hcore,hsecond,_⟩ := C.exists_frattiniParityProfile S hG (d := d) rfl (C.weight_le_of_card hG)
  let H := P.tailHeight
  let r := P.layout.layerSize 2
  let s := P.coreSize
  let x := P.firstExcess
  let B := P.totalBreadth
  let K := P.higherPairs
  let D := d.choose 2
  have hm : 3072≤m := hz.trans (Nat.sub_le ..)
  have hc : 3≤m := by omega
  rw [W.card_ordinary_third hG hc,Nat.log2_two_pow] at ht hsize
  change 2≤H at ht
  change 16*H^2≤z at hsize
  have hsplit := first_excess_split (P := P) hc
  change d+x+P.height 2+H=m at hsplit
  have hrh : r≤P.height 2 := layerSize_le_height P 2
  have hdz : d+z=m := Nat.add_sub_of_le (by omega)
  have hr : r+H≤z := by omega
  have hsd : s≤d := Nat.le_of_lt_succ P.2.2.1.isLt
  have hK : K≤H^2 := (simsHigherHeightPairs_le_half P.height m).trans (Nat.div_le_self ..)
  have hraw := W.totalExponent_add_firstExcess_le hc
  change P.totalExponent+x*D+r^2+(d-s).choose 2*B ≤ z*D+d*z+s*(r*H+K)+H^2 at hraw
  have hraw0 : P.totalExponent≤z*D+d*z+d*z*H+H^2 := by
    have hh := Nat.mul_le_mul_left s hK
    have hmix := Nat.mul_le_mul_left (s*H) hr
    have hbound := Nat.mul_le_mul_right (z*H) hsd
    nlinarith only [hh,hmix,hbound,hraw,Nat.zero_le (x*D),Nat.zero_le (r^2),Nat.zero_le ((d-s).choose 2*B)]
  have hDR : (D:ℝ)=(d:ℝ)*(d-1)/2 := Nat.cast_choose_two ℝ d
  have hE : (P.totalExponent:ℝ)≤(z:ℝ)*d^2/2+d*z+d*z*H+H^2 := by
    have he := (Nat.cast_le (α := ℝ)).mpr hraw0
    push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at he
    rw [hDR] at he
    nlinarith only [he,mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (Nat.cast_nonneg (α := ℝ) z)]
  have raw_old (he : (P.totalExponent:ℝ) ≤ simsLogProfileBudget m) : HasSimsSubsetLogProfile m G :=
    (show HasSimsLogProfile m G from ⟨⟨d,by omega⟩,⟨⟨m,by omega⟩,hc⟩,P,Or.inl ⟨⟨W⟩,he⟩⟩).rankLog (by omega) |>.subsetLog
  by_cases hlo : 3*d≤5*z
  · exact raw_old (variable_height_low_rank_real (by exact_mod_cast hz) (Nat.cast_nonneg _)
      (by exact_mod_cast hdz) (by exact_mod_cast hlo) (by exact_mod_cast hsize) hE)
  by_cases hhi : 5*z≤d
  · exact raw_old (variable_height_high_rank_real (by exact_mod_cast hz)
      (by exact_mod_cast hdz) (by exact_mod_cast hhi) (by exact_mod_cast hsize) hE)
  by_cases hw : 96≤s ∧ r+4≤(s-1).choose 2
  · have hp : HasSimsLogProfile m G := ⟨⟨d,by omega⟩,⟨⟨m,by omega⟩,hc⟩,P,Or.inr
        ⟨W,Or.inr ⟨S,hcore,hsecond,hw.1,hw.2,Or.inl (by change 5*z≤3*d; omega)⟩⟩⟩
    exact (hp.rankLog (by omega)).subsetLog
  have hs := simsCore_sq_le_three_mul_of_triangular_complement hz (show r≤z by omega)
    (show s≤95 ∨ ¬ r+4≤(s-1).choose 2 by omega)
  have horder (hx : x≤1) : r+H+x=z := by
    have hu : ∀ j, P.radixExponent 2 j=1 := by
      by_cases he : x=0
      · exact W.second_radix_one_of_binaryFirst (P.binaryFirst_of_zero_firstExcess he)
      · exact W.radix_one_of_single_firstExcess hG rfl (show x=1 by omega) le_rfl
    have hh : P.height 2=r := by change (∑ j, P.radixExponent 2 j)=r; simp [hu,r]
    omega
  have hcredit : 2≤x+B := by
    by_cases hx : x=0
    · have hh : 2≤B := W.two_le_totalBreadth_of_binary_third hc (P.binaryFirst_of_zero_firstExcess hx) ht
      omega
    have hb : 1≤B := by
      have hh := Finset.sum_le_sum (fun i (hi : i ∈ Finset.Ico 2 m) => W.successor_le_breadth hi)
      rw [← Finset.mul_sum,Finset.sum_Ico_add'] at hh
      change (∑ i ∈ Finset.Ico (2+1) (m+1),P.height i) ≤ s*B at hh
      rw [Finset.Ico_add_one_right_eq_Icc] at hh
      change H≤s*B at hh
      by_contra! hn
      rw [show B=0 by omega,Nat.mul_zero] at hh
      omega
    omega
  have h := variable_height_small_core_cost (E := P.totalExponent) hz (show d≤5*z by omega) hsd hs hsize hK hr horder hcredit hraw
  have he := (Nat.cast_le (α := ℝ)).mpr h
  change ((2*P.totalExponent+4*D:ℕ):ℝ)≤((2*(z*D+d*z)+z^2:ℕ):ℝ) at he
  push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at he
  have hzR : (z:ℝ)=(m:ℝ)-d := by exact_mod_cast (show (z:ℤ)=(m:ℤ)-d by omega)
  have hh := variable_height_subset_real (m := (m:ℝ)) (d := (d:ℝ)) (by exact_mod_cast hm) (by exact_mod_cast (show m≤2*d by omega))
  dsimp only at hh
  rw [← hzR,← hDR] at hh
  refine ⟨⟨d,by omega⟩,⟨⟨m,by omega⟩,hc⟩,P,Or.inl ⟨⟨W⟩,?_⟩⟩
  unfold simsSubsetLogBudget higmanExponent
  push_cast
  rw [← hzR]
  nlinarith only [he,hh]

end Erdos1160.Higman
