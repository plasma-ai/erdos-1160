module

public import Erdos1160.HigmanSimsFiniteMediumMixedTailBudget
public import Erdos1160.HigmanSimsLogProfileBudget
import all Erdos1160.HigmanSimsFirstHeightBudget
import Erdos1160.HigmanSimsFrattiniParity
import Erdos1160.HigmanSimsSingleExcessFiniteBudget
import all Erdos1160.HigmanSimsThirdBreadthRank

/-! # The ordered tail charge on actual binary group charts -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

private theorem finite_mixed_tail_core_cast {r s : ℕ} (h : s≤95 ∨ ¬r+4≤(s-1).choose 2) :
    (s:ℝ)≤95 ∨ (s:ℝ)^2≤2*(r:ℝ)+3*s+4 := by
  by_cases hsmall : s≤95
  · exact Or.inl (by exact_mod_cast hsmall)
  have hchoose : (s-1).choose 2≤r+3 := by omega
  have hc := (Nat.cast_le (α := ℝ)).mpr hchoose
  push_cast only [Nat.cast_add,Nat.cast_ofNat] at hc
  rw [Nat.cast_choose_two,Nat.cast_sub (by omega : 1≤s),Nat.cast_one] at hc
  exact Or.inr (by nlinarith only [hc])

private theorem SimsOuterProfile.Witness.finite_mixed_tail_profile_data {m d c : ℕ}
    {G : FiniteGrp.{0}} [Group.IsNilpotent G] {P : SimsOuterProfile m d c} (W : P.Witness G)
    (hc : 3≤c) :
    let z := m-d
    let r := P.layout.layerSize 2
    let s := P.coreSize
    let H := P.tailHeight
    let B := P.totalBreadth
    let F := Nat.card P.sites.Mixed
    let T := P.higherPairs
    r+H≤z ∧ H≤s*B ∧ 2*T≤H^2 ∧ F≤s*r ∧ 3*(F:ℝ)≤((s:ℝ)+1)*s*((s:ℝ)-1) := by
  intro z r s H B F T
  have hsplit := first_excess_split (P := P) hc
  have hr := layerSize_le_height P 2
  have hrH : r+H≤z := by dsimp only [r,H,z]; omega
  have hh := Finset.sum_le_sum (fun i (hi : i ∈ Finset.Ico 2 c) => W.successor_le_breadth hi)
  rw [← Finset.mul_sum,Finset.sum_Ico_add'] at hh
  have hHB : H≤s*B := by simpa only [H,s,B,SimsOuterProfile.tailHeight,SimsOuterProfile.totalBreadth,
    Nat.reduceAdd,Finset.Ico_add_one_right_eq_Icc] using hh
  have hT : 2*T≤H^2 := by
    have hh := (Nat.le_div_iff_mul_le (by decide : 0<2)).mp (simsHigherHeightPairs_le_half P.height c)
    change T*2≤H^2 at hh
    omega
  have hFsr : F≤s*r := by
    dsimp only [F]
    rw [P.sites.card_mixed]
    exact (Nat.sub_le _ _).trans ((Finset.card_le_univ _).trans_eq
      (by rw [Fintype.card_fin]; exact Nat.mul_comm _ _))
  have hfan := (Nat.cast_le (α := ℝ)).mpr P.sites.three_mul_card_mixed_le
  push_cast only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,Nat.cast_choose_two] at hfan
  have hfan' : 3*(F:ℝ)≤((s:ℝ)+1)*s*((s:ℝ)-1) := by dsimp only [F,s]; nlinarith only [hfan]
  exact ⟨hrH,hHB,hT,hFsr,hfan'⟩

/-- Ordered mixed sites absorb the tail square on a realized profile at complement 8192. -/
theorem SimsOuterProfile.Witness.finite_mixed_tail_charge {m d c : ℕ}
    {G : FiniteGrp.{0}} [Group.IsNilpotent G] {P : SimsOuterProfile m d c} (W : P.Witness G)
    (hc : 3≤c) (hz : 8192≤m-d)
    (htri : P.coreSize≤95 ∨ ¬P.layout.layerSize 2+4≤(P.coreSize-1).choose 2) :
    ((Nat.card P.sites.Mixed*P.tailHeight+P.coreSize*P.higherPairs+P.tailHeight^2:ℕ):ℝ)≤
      (1401/1000:ℝ)*((m-d:ℕ):ℝ)^2*P.totalBreadth := by
  let z := m-d
  let r := P.layout.layerSize 2
  let s := P.coreSize
  let H := P.tailHeight
  let B := P.totalBreadth
  let F := Nat.card P.sites.Mixed
  let T := P.higherPairs
  obtain ⟨hrH,hHB,hT,_,hfan⟩ := W.finite_mixed_tail_profile_data hc
  change ((F*H+s*T+H^2:ℕ):ℝ)≤(1401/1000:ℝ)*(z:ℝ)^2*B
  push_cast only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow]
  exact Erdos1160.Higman.finite_mixed_tail_charge (by exact_mod_cast hz) (Nat.cast_nonneg r)
    (Nat.cast_nonneg s) (Nat.cast_nonneg F) (Nat.cast_nonneg H) (Nat.cast_nonneg B)
    (by exact_mod_cast hrH) (by exact_mod_cast hHB) (by exact_mod_cast hT)
    (finite_mixed_tail_core_cast htri) hfan

/-- Ordered mixed sites absorb the tail square on a realized profile at complement 6144. -/
theorem SimsOuterProfile.Witness.finite_mixed_tail_charge_from_6144 {m d c : ℕ}
    {G : FiniteGrp.{0}} [Group.IsNilpotent G] {P : SimsOuterProfile m d c} (W : P.Witness G)
    (hc : 3≤c) (hz : 6144≤m-d)
    (htri : P.coreSize≤95 ∨ ¬P.layout.layerSize 2+4≤(P.coreSize-1).choose 2) :
    ((Nat.card P.sites.Mixed*P.tailHeight+P.coreSize*P.higherPairs+P.tailHeight^2:ℕ):ℝ)≤
      (141/100:ℝ)*((m-d:ℕ):ℝ)^2*P.totalBreadth := by
  let z := m-d
  let r := P.layout.layerSize 2
  let s := P.coreSize
  let H := P.tailHeight
  let B := P.totalBreadth
  let F := Nat.card P.sites.Mixed
  let T := P.higherPairs
  obtain ⟨hrH,hHB,hT,hFsr,hfan⟩ := W.finite_mixed_tail_profile_data hc
  change ((F*H+s*T+H^2:ℕ):ℝ)≤(141/100:ℝ)*(z:ℝ)^2*B
  push_cast only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow]
  exact Erdos1160.Higman.finite_mixed_tail_charge_from_6144 (by exact_mod_cast hz) (Nat.cast_nonneg r)
    (Nat.cast_nonneg s) (Nat.cast_nonneg F) (Nat.cast_nonneg H) (Nat.cast_nonneg B)
    (by exact_mod_cast hrH) (by exact_mod_cast hHB) (by exact_mod_cast hT) (by exact_mod_cast hFsr)
    (finite_mixed_tail_core_cast htri) hfan

/-- After paying the full tail charge, a squared rank gap of twenty-four
complements pays the remaining metadata. -/
private theorem finite_log_of_upper_rank_square {m d z E : ℝ}
    (hz : 6144≤z) (hlo : 17*z≤10*d) (hhi : d≤5*z) (hm : d+z=m)
    (hgap : 24*z≤(d-2*z)^2) (hE : E≤z*(d*(d-1)/2)+d*z) :
    E≤(2/27:ℝ)*m^3-(8/25:ℝ)*m^2 := by
  have hz₀ : 0≤z := by linarith only [hz]
  have hd₀ : 0≤d := by linarith only [hlo,hz₀]
  by_cases hd : 10*d≤21*z
  · have hdef : (2/27:ℝ)*m^3-z*d^2/2=(4*d+z)*(d-2*z)^2/54 := by rw [← hm]; ring
    have hprice : 54*((8/25:ℝ)*m^2+d*z/2)≤24*z*(4*d+z) := by
      rw [← hm]
      nlinarith only [mul_nonneg hd₀ (sub_nonneg.mpr hd),
        mul_nonneg hz₀ (sub_nonneg.mpr hd),sq_nonneg z]
    have hgap' := mul_le_mul_of_nonneg_right hgap (show 0≤4*d+z by linarith only [hd₀,hz₀])
    nlinarith only [hdef,hprice,hgap',hE]
  · have hwidth : z^2≤100*(d-2*z)^2 := by
      nlinarith only [mul_nonneg (show 0≤10*(d-2*z)-z by linarith only [hd])
        (show 0≤10*(d-2*z)+z by linarith only [hd,hz₀])]
    have hgap' : 40*z≤(d-2*z)^2 := by
      nlinarith only [hwidth,mul_nonneg hz₀ (sub_nonneg.mpr hz),hz₀]
    exact finite_log_of_rank_square hz₀ (by linarith only [hlo,hz₀]) hhi hm hgap'
      (by nlinarith only [hE,sq_nonneg z])

/-- At complement 6144, either the cubic rank deficit or two excess first-layer bits
pay the logarithmic budget throughout the upper rank range. -/
theorem hasSimsLogProfile_of_finite_upper_rank_tail_from_6144 {m : ℕ} {G : FiniteGrp.{0}}
    (hG : Nat.card G=2^m) (hz : 6144≤m-Group.rank G)
    (hlo : 17*(m-Group.rank G)≤10*Group.rank G) (hhi : Group.rank G≤5*(m-Group.rank G))
    (hpaid : (24:ℝ)*(m-Group.rank G:ℕ)≤((Group.rank G:ℝ)-2*(m-Group.rank G:ℕ))^2 ∨
      Group.rank G+2≤(Nat.card (Abelianization G)).log2) : HasSimsLogProfile m G := by
  let : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
  let d := Group.rank G
  let z := m-d
  change 6144≤z at hz
  change 17*z≤10*d at hlo
  change d≤5*z at hhi
  have hdm : d≤m := by dsimp only [z] at hz; omega
  have hdz := Nat.add_sub_of_le hdm
  have hdm' : (d:ℝ)+z=m := by exact_mod_cast hdz
  have hm : 256≤m := by omega
  have hc : 3≤m := by omega
  obtain ⟨S,⟨C⟩⟩ := exists_simsPrescribedChart (IsPGroup.of_card hG)
  obtain ⟨P,W,hcore,hsecond,_⟩ := C.exists_frattiniParityProfile S hG (d := d) rfl (C.weight_le_of_card hG)
  let r := P.layout.layerSize 2
  let s := P.coreSize
  let H := P.tailHeight
  let B := P.totalBreadth
  let F := Nat.card P.sites.Mixed
  let T := P.higherPairs
  let Q := (d-s).choose 2
  let x := P.firstExcess
  refine ⟨⟨d,by omega⟩,⟨⟨m,by omega⟩,hc⟩,P,?_⟩
  by_cases hw : 96≤s ∧ r+4≤(s-1).choose 2
  · exact Or.inr ⟨W,Or.inr ⟨S,hcore,hsecond,hw.1,hw.2,Or.inl (show 5*z≤3*d by omega)⟩⟩
  have htri : s≤95 ∨ ¬r+4≤(s-1).choose 2 := by omega
  have hsplit := first_excess_split (P := P) hc
  have hr := layerSize_le_height P 2
  have hrz : r≤z := by dsimp only [r,z]; omega
  have hzR : (6144:ℝ)≤z := by exact_mod_cast hz
  have hrzR : (r:ℝ)≤z := by exact_mod_cast hrz
  have hs := finite_mixed_tail_core_fraction_from_6144 hzR (Nat.cast_nonneg s) hrzR (finite_mixed_tail_core_cast htri)
  have hsd : s≤d := Nat.le_of_lt_succ P.2.2.1.isLt
  have hQ : (141/100:ℝ)*(z:ℝ)^2≤Q := by
    dsimp only [Q]
    rw [Nat.cast_choose_two,Nat.cast_sub hsd]
    exact finite_mixed_tail_outside_pairs_from_6144 (by exact_mod_cast hz) (by exact_mod_cast hlo) hs
  have htail := W.finite_mixed_tail_charge_from_6144 hc hz htri
  change ((F*H+s*T+H^2:ℕ):ℝ)≤(141/100:ℝ)*(z:ℝ)^2*B at htail
  push_cast only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow] at htail
  have hraw := W.totalExponent_add_firstExcess_le_ordered hc
  change P.totalExponent+x*d.choose 2+r^2+Q*B≤z*d.choose 2+d*z+F*H+s*T+H^2 at hraw
  have hrawR := (Nat.cast_le (α := ℝ)).mpr hraw
  push_cast only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_choose_two] at hrawR
  have hcost : (P.totalExponent:ℝ)+x*((d:ℝ)*(d-1)/2)≤(z:ℝ)*((d:ℝ)*(d-1)/2)+d*z := by
    nlinarith only [hrawR,htail,mul_le_mul_of_nonneg_right hQ (Nat.cast_nonneg (α := ℝ) B),
      sq_nonneg (r:ℝ),mul_nonneg (sq_nonneg (z:ℝ)) (Nat.cast_nonneg (α := ℝ) B)]
  have hpair : 0≤(d:ℝ)*(d-1)/2 := by rw [← Nat.cast_choose_two]; positivity
  refine Or.inl ⟨⟨W⟩,?_⟩
  unfold simsLogProfileBudget
  rcases hpaid with hgap | hA
  · exact finite_log_of_upper_rank_square hzR (by exact_mod_cast hlo) (by exact_mod_cast hhi) hdm' hgap
      (by nlinarith only [hcost,mul_nonneg (Nat.cast_nonneg (α := ℝ) x) hpair])
  · rw [W.card_abelianization,Nat.log2_two_pow] at hA
    have hx : 2≤(x:ℝ) := by exact_mod_cast (show 2≤x by change 2≤P.height 1-d; omega)
    exact two_excess_base_with_linear (by exact_mod_cast hm) (Nat.cast_nonneg d) (Nat.cast_nonneg z) hdm'
      (by nlinarith only [hcost,mul_nonneg (sub_nonneg.mpr hx) hpair,Nat.cast_nonneg (α := ℝ) m])

theorem hasSimsLogProfile_of_finite_upper_rank_tail_of_gap {m : ℕ} {G : FiniteGrp.{0}}
    (hG : Nat.card G=2^m) (hz : 8192≤m-Group.rank G)
    (hlo : 17*(m-Group.rank G)≤10*Group.rank G) (hhi : Group.rank G≤5*(m-Group.rank G))
    (hpaid : (24:ℝ)*(m-Group.rank G:ℕ)≤((Group.rank G:ℝ)-2*(m-Group.rank G:ℕ))^2 ∨
      Group.rank G+2≤(Nat.card (Abelianization G)).log2) : HasSimsLogProfile m G := by
  exact hasSimsLogProfile_of_finite_upper_rank_tail_from_6144 hG (by omega) hlo hhi hpaid

/-- The earlier forty-complement criterion follows from the tighter rank gap. -/
theorem hasSimsLogProfile_of_finite_upper_rank_tail {m : ℕ} {G : FiniteGrp.{0}}
    (hG : Nat.card G=2^m) (hz : 8192≤m-Group.rank G)
    (hlo : 17*(m-Group.rank G)≤10*Group.rank G) (hhi : Group.rank G≤5*(m-Group.rank G))
    (hpaid : (40:ℝ)*(m-Group.rank G:ℕ)≤((Group.rank G:ℝ)-2*(m-Group.rank G:ℕ))^2 ∨
      Group.rank G+2≤(Nat.card (Abelianization G)).log2) : HasSimsLogProfile m G := by
  apply hasSimsLogProfile_of_finite_upper_rank_tail_of_gap hG hz hlo hhi
  exact hpaid.imp (fun h => by linarith only [h,Nat.cast_nonneg (α := ℝ) (m-Group.rank G)]) id

/-- Outside the rank interval from 389/200 to 411/200 times the complement,
the squared rank deficit pays the logarithmic count. -/
theorem hasSimsLogProfile_of_finite_upper_rank_off_band {m : ℕ} {G : FiniteGrp.{0}}
    (hG : Nat.card G=2^m) (hz : 8192≤m-Group.rank G)
    (hlo : 17*(m-Group.rank G)≤10*Group.rank G) (hhi : Group.rank G≤5*(m-Group.rank G))
    (hfar : 200*Group.rank G≤389*(m-Group.rank G) ∨ 411*(m-Group.rank G)≤200*Group.rank G) :
    HasSimsLogProfile m G := by
  apply hasSimsLogProfile_of_finite_upper_rank_tail_of_gap hG hz hlo hhi
  left
  let d := Group.rank G
  let z := m-d
  change 8192≤z at hz
  change 200*d≤389*z ∨ 411*z≤200*d at hfar
  change 24*(z:ℝ)≤((d:ℝ)-2*z)^2
  have hzR : (8192:ℝ)≤z := by exact_mod_cast hz
  have hz₀ := Nat.cast_nonneg (α := ℝ) z
  have hsq : 121*(z:ℝ)^2≤40000*((d:ℝ)-2*z)^2 := by
    rcases hfar with h | h
    · have hR : 200*(d:ℝ)≤389*(z:ℝ) := by exact_mod_cast h
      nlinarith only [mul_nonneg (show 0≤200*(2*(z:ℝ)-d)-11*z by linarith only [hR])
        (show 0≤200*(2*(z:ℝ)-d)+11*z by linarith only [hR,hz₀])]
    · have hR : 411*(z:ℝ)≤200*(d:ℝ) := by exact_mod_cast h
      nlinarith only [mul_nonneg (show 0≤200*((d:ℝ)-2*z)-11*z by linarith only [hR])
        (show 0≤200*((d:ℝ)-2*z)+11*z by linarith only [hR,hz₀])]
  nlinarith only [hsq,mul_nonneg hz₀ (sub_nonneg.mpr hzR),hz₀]

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.hasSimsLogProfile_of_finite_upper_rank_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.hasSimsLogProfile_of_finite_upper_rank_tail

/-- info: 'Erdos1160.Higman.hasSimsLogProfile_of_finite_upper_rank_off_band' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.hasSimsLogProfile_of_finite_upper_rank_off_band

/-- info: 'Erdos1160.Higman.hasSimsLogProfile_of_finite_upper_rank_tail_from_6144' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.hasSimsLogProfile_of_finite_upper_rank_tail_from_6144
