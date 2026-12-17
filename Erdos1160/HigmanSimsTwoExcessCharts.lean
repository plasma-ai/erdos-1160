module

public import Erdos1160.HigmanSimsTwoExcessCancellation
public import Erdos1160.HigmanSimsVariableHeightCharts
import all Erdos1160.HigmanSimsFirstHeightBudget
import all Erdos1160.HigmanSimsRawBreadthDepth
import all Erdos1160.HigmanSimsShallowLeastCore

/-! # Arbitrary ordinary third height with two excess abelianization bits -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- A group with two excess abelianization bits is counted throughout the
upper rank band, independently of later radices, heights and breadth. -/
theorem hasSimsLogProfile_of_two_excess {m : ℕ} {G : FiniteGrp.{0}}
    (hG : Nat.card G=2^m) (hz : 30000≤m-Group.rank G)
    (hd : 5*(m-Group.rank G)≤3*Group.rank G)
    (hx : Group.rank G+2≤(Nat.card (Abelianization G)).log2) :
    HasSimsLogProfile m G := by
  let : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
  let d := Group.rank G
  let z := m-d
  change 30000≤z at hz
  change 5*z≤3*d at hd
  have hm : 256≤m := (show 256≤z by omega).trans (Nat.sub_le ..)
  have hc : 3≤m := by omega
  obtain ⟨S,⟨C⟩⟩ := exists_simsPrescribedChart (IsPGroup.of_card hG)
  obtain ⟨P,W,hcore,hsecond,_⟩ := C.exists_frattiniParityProfile S hG (d := d) rfl (C.weight_le_of_card hG)
  let r := P.layout.layerSize 2
  let s := P.coreSize
  let H := P.tailHeight
  let K := r*H+P.higherPairs
  let B := P.totalBreadth
  let x := P.firstExcess
  have hsplit := first_excess_split (P := P) hc
  change d+x+P.height 2+H=m at hsplit
  have hdz : d+z=m := Nat.add_sub_of_le (by omega)
  have hr : r≤P.height 2 := layerSize_le_height P 2
  have hRH : r+H≤z := by omega
  have hsd : s≤d := Nat.le_of_lt_succ P.2.2.1.isLt
  rw [W.card_abelianization,Nat.log2_two_pow] at hx
  change d+2≤P.height 1 at hx
  have hx' : 2≤x := by change 2≤P.height 1-d; omega
  refine ⟨⟨d,by omega⟩,⟨⟨m,by omega⟩,hc⟩,P,?_⟩
  by_cases hw : 96≤s ∧ r+4≤(s-1).choose 2
  · exact Or.inr ⟨W,Or.inr ⟨S,hcore,hsecond,hw.1,hw.2,Or.inl hd⟩⟩
  have hsq := simsCore_sq_le_three_mul_of_triangular_complement
    (show 3072≤z by omega) (show r≤z by omega) (show s≤95 ∨ ¬r+4≤(s-1).choose 2 by omega)
  have htri : (s:ℝ)≤95 ∨ (96≤(s:ℝ) ∧ (s:ℝ)^2≤2*(r:ℝ)+3*s+4) := by
    by_cases hsmall : s≤95
    · exact Or.inl (by exact_mod_cast hsmall)
    have ht : (s-1).choose 2≤r+3 := by omega
    have he := (Nat.cast_le (α := ℝ)).mpr ht
    push_cast only [Nat.cast_add,Nat.cast_ofNat] at he
    rw [Nat.cast_choose_two,Nat.cast_sub (by omega : 1≤s),Nat.cast_one] at he
    exact Or.inr ⟨by exact_mod_cast (by omega : 96≤s),by nlinarith only [he]⟩
  have hHB := Finset.sum_le_sum (fun i (hi : i ∈ Finset.Ico 2 m) => W.successor_le_breadth hi)
  rw [← Finset.mul_sum,Finset.sum_Ico_add'] at hHB
  change (∑ i ∈ Finset.Ico (2+1) (m+1),P.height i)≤s*B at hHB
  rw [Finset.Ico_add_one_right_eq_Icc] at hHB
  change H≤s*B at hHB
  have hT : P.higherPairs≤H^2 := (simsHigherHeightPairs_le_half P.height m).trans (Nat.div_le_self ..)
  have hK : K≤z*H := by
    dsimp only [K]
    nlinarith only [hT,Nat.mul_le_mul_right H hRH]
  have hraw := W.totalExponent_add_firstExcess_le hc
  change P.totalExponent+x*d.choose 2+r^2+(d-s).choose 2*B≤z*d.choose 2+d*z+s*K+H^2 at hraw
  have hrR := (Nat.cast_le (α := ℝ)).mpr hraw
  push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_choose_two,
    Nat.cast_sub hsd] at hrR
  refine Or.inl ⟨⟨W⟩,?_⟩
  unfold simsLogProfileBudget
  exact two_excess_breadth_log_budget (by exact_mod_cast hm) (by exact_mod_cast hdz)
    (by exact_mod_cast hz) (by exact_mod_cast hd) (Nat.cast_nonneg s) (Nat.cast_nonneg r)
    (Nat.cast_nonneg H) (Nat.cast_nonneg B) (by exact_mod_cast hRH) (by exact_mod_cast hHB)
    (by exact_mod_cast hK) (by exact_mod_cast hsq) htri (by exact_mod_cast hx') hrR

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.hasSimsLogProfile_of_two_excess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.hasSimsLogProfile_of_two_excess
