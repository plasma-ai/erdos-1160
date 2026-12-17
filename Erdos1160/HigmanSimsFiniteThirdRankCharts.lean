module

public import Erdos1160.HigmanSimsFiniteThirdRankBudget
public import Erdos1160.HigmanSimsFiniteSmallThirdRankBudget
public import Erdos1160.HigmanSimsMillionRemainder
import all Erdos1160.HigmanSimsFiniteMixedTailCharts
import all Erdos1160.HigmanSimsFirstHeightBudget
import all Erdos1160.HigmanSimsThirdBreadthRank
import all Erdos1160.HigmanSimsSingleExcessBreadthBudget
import all Erdos1160.HigmanSimsRawBreadthDepth
import all Erdos1160.HigmanSimsShallowLeastCore

/-! # Binary third factors of order at least four -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

private theorem third_height_allowance {j b : ℕ} (hj : j=1 ∨ j=2) (hl : j≤b) (hu : b≤9) :
    3*(b+1).choose 2≤18*(b-j)+9 := by
  rcases hj with rfl | rfl <;> interval_cases b <;> decide

/-- The elementary third factor limits how much of the tail a small total
breadth can occupy. The first one or two breadth units leave at most 36 bits. -/
private theorem third_tail_shortfall {m d c j : ℕ} {G : FiniteGrp.{0}} [Group.IsNilpotent G]
    {P : SimsOuterProfile m d c} (W : P.Witness G) (hc : 3≤c)
    (h₂ : ∀ i, P.radixExponent 2 i=1) (h₃ : ∀ i, P.radixExponent 3 i=1)
    (hj : j=1 ∨ j=2) (hb : j≤P.breadth 2) (hB : P.totalBreadth≤9) :
    (P.tailHeight:ℝ)≤(P.coreSize:ℝ)*((P.totalBreadth:ℝ)-j)+36 := by
  let s := P.coreSize
  let B := P.totalBreadth
  let b := P.breadth 2
  have hi : 2 ∈ Finset.Ico 2 c := Finset.mem_Ico.mpr ⟨le_rfl,by omega⟩
  have hbB : b≤B := Finset.single_le_sum (f := P.breadth) (fun _ _ => Nat.zero_le _) hi
  have hH := tail_add_secondBreadth_le W hc
  change P.tailHeight+s*b≤s*B+P.height 3 at hH
  have hthird := W.third_height_le_of_elementary_second_third h₂ h₃
  change P.height 3≤3*(b+1).choose 2 at hthird
  have hsucc := W.successor_le_breadth hi
  change P.height 3≤s*b at hsucc
  have hshort : P.tailHeight+s*j≤s*B+36 := by
    by_cases hs : s≤18
    · have hp := Nat.mul_le_mul hs (show j≤2 by omega)
      omega
    have ht : P.height 3≤18*(b-j)+9 := hthird.trans (third_height_allowance hj hb (by omega))
    have hweight := Nat.mul_le_mul_right (b-j) (show 18≤s by omega)
    have he := congrArg (s*·) (Nat.sub_add_cancel (show j≤b from hb))
    rw [Nat.mul_add] at he
    nlinarith only [ht,hweight,he,hH]
  have h := (Nat.cast_le (α := ℝ)).mpr hshort
  push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at h
  change (P.tailHeight:ℝ)≤(s:ℝ)*((B:ℝ)-j)+36
  linarith only [h]

/-- Ordered mixed sites use at most seven fifths of the squared rank complement
per breadth dimension below the previous million-scale threshold. -/
theorem SimsOuterProfile.Witness.finite_third_ordered_mixed_cost {m d c : ℕ}
    {G : FiniteGrp.{0}} [Group.IsNilpotent G] {P : SimsOuterProfile m d c} (W : P.Witness G)
    (hc : 3≤c) (hz : 65536≤m-d)
    (htri : P.coreSize≤95 ∨ ¬P.layout.layerSize 2+4≤(P.coreSize-1).choose 2) :
    ((Nat.card P.sites.Mixed*P.tailHeight+P.coreSize*P.higherPairs:ℕ):ℝ)≤
      (7/5:ℝ)*((m-d:ℕ):ℝ)^2*P.totalBreadth := by
  let z := m-d
  let r := P.layout.layerSize 2
  let s := P.coreSize
  let H := P.tailHeight
  let F := Nat.card P.sites.Mixed
  let T := P.higherPairs
  let B := P.totalBreadth
  have hsplit := first_excess_split (P := P) hc
  have hr := layerSize_le_height P 2
  have hn : r+H≤z := by dsimp only [z,r,H]; omega
  have hh := Finset.sum_le_sum (fun i (hi : i ∈ Finset.Ico 2 c) => W.successor_le_breadth hi)
  rw [← Finset.mul_sum,Finset.sum_Ico_add'] at hh
  have hHB : H≤s*B := by simpa only [H,s,B,SimsOuterProfile.tailHeight,SimsOuterProfile.totalBreadth,
    Nat.reduceAdd,Finset.Ico_add_one_right_eq_Icc] using hh
  change ((F*H+s*T:ℕ):ℝ)≤(7/5:ℝ)*(z:ℝ)^2*B
  push_cast only [Nat.cast_mul,Nat.cast_add]
  by_cases hs : s≤95
  · have hF : F≤s*r := by
      dsimp only [F]; rw [P.sites.card_mixed]
      exact (Nat.sub_le _ _).trans ((Finset.card_le_univ _).trans_eq (by rw [Fintype.card_fin]; exact Nat.mul_comm _ _))
    have hK : r*H+T≤z*H := (height_pair_bounds (P := P) hc).2.2
    have hs' : s^2≤z := by have ht := Nat.pow_le_pow_left hs 2; change 65536≤z at hz; omega
    have he : F*H+s*T≤z^2*B := by
      nlinarith only [Nat.mul_le_mul_right H hF,Nat.mul_le_mul_left s hK,
        Nat.mul_le_mul_left (s*z) hHB,Nat.mul_le_mul_right (z*B) hs']
    have hR := (Nat.cast_le (α := ℝ)).mpr he
    push_cast only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow] at hR
    nlinarith only [hR,mul_nonneg (sq_nonneg (z:ℝ)) (Nat.cast_nonneg (α := ℝ) B)]
  have hgap : (s-1).choose 2≤r+3 := by change s≤95 ∨ ¬r+4≤(s-1).choose 2 at htri; omega
  have htr : s.choose 2≤r+s+2 := by
    have he : s.choose 2=(s-1).choose 2+(s-1) := by
      conv_lhs => rw [show s=(s-1)+1 by omega]
      rw [Nat.choose_succ_succ' (s-1) 1,Nat.choose_one_right,Nat.add_comm]
    omega
  have hchoose : ((s.choose 2:ℕ):ℝ)≤r+s+2 := by exact_mod_cast htr
  rw [Nat.cast_choose_two] at hchoose
  have hss : (s:ℝ)*(s+1)≤2*r+4*(s+2) := by nlinarith only [hchoose]
  have hsq := simsCore_sq_le_three_mul_of_triangular_complement (show 3072≤z by omega)
    (show r≤z by omega) htri
  have hsz := finite_third_core_fraction (z := (z:ℝ)) (by exact_mod_cast hz) (Nat.cast_nonneg s)
    (by exact_mod_cast hsq)
  have hs96 : (96:ℝ)≤s := by exact_mod_cast (show 96≤s by omega)
  have hfan := P.sites.three_mul_card_mixed_le.trans (Nat.mul_le_mul_left _ htr)
  have hT := (Nat.le_div_iff_mul_le (by decide : 0<2)).mp (simsHigherHeightPairs_le_half P.height c)
  change T*2≤H^2 at hT
  exact finite_third_ordered_cost (Nat.cast_nonneg z) (Nat.cast_nonneg r) (Nat.cast_nonneg s)
    (Nat.cast_nonneg F) (Nat.cast_nonneg H) (Nat.cast_nonneg B) (by exact_mod_cast hn)
    (by linarith only [hsz,hs96]) hss (by exact_mod_cast hfan) (by exact_mod_cast hHB)
    (by exact_mod_cast (show 2*T≤H^2 by omega))

/-- At most one excess bit and a nontrivial third ordinary factor pay the logarithmic budget from complement 8192.
For binary abelianization the third factor must have order at least four. -/
theorem hasSimsLogProfile_of_small_finite_third_rank {m : ℕ} {G : FiniteGrp.{0}}
    (hG : Nat.card G=2^m) (hz : 8192≤m-Group.rank G)
    (hlo : 193*(m-Group.rank G)≤100*Group.rank G)
    (hhi : 100*Group.rank G≤207*(m-Group.rank G))
    (hA : (Nat.card (Abelianization G)).log2≤Group.rank G+1)
    (hthird : 2≤Nat.card (SimsOrdinaryLayer G 2))
    (hbinary : (Nat.card (Abelianization G)).log2≤Group.rank G → 4≤Nat.card (SimsOrdinaryLayer G 2)) : HasSimsLogProfile m G := by
  let : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
  let d := Group.rank G
  let z := m-d
  change 8192≤z at hz
  change 193*z≤100*d at hlo
  change 100*d≤207*z at hhi
  have hdm : d≤m := by dsimp only [z] at hz; omega
  have hdz : d+z=m := Nat.add_sub_of_le hdm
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
  let j := 2-x
  rw [W.card_abelianization,Nat.log2_two_pow] at hA hbinary
  change P.height 1≤d+1 at hA
  have hx : x≤1 := by change P.height 1-d≤1; omega
  have hj : j=1 ∨ j=2 := by dsimp only [j]; omega
  have hjR : (j:ℝ)=1 ∨ (j:ℝ)=2 := by rcases hj with h | h <;> simp [h]
  have hrads (k : ℕ) (hk : 2≤k) : ∀ i, P.radixExponent k i=1 := by
    by_cases he : x=0
    · exact W.radix_one_of_binaryFirst (P.binaryFirst_of_zero_firstExcess he) (by omega)
    · exact W.radix_one_of_single_firstExcess hG rfl (show x=1 by omega) hk
  have h₂ := hrads 2 le_rfl
  have h₃rad := hrads 3 (by decide)
  have h₂ht : P.height 2=r := by change (∑ j, P.radixExponent 2 j)=r; simp [h₂,r]
  have ho := first_excess_split (P := P) hc
  change d+x+P.height 2+H=m at ho
  have horder : x+r+H=z := by omega
  have h₃ := W.chart.actual.card_homogeneousLayer_eq_two_pow (by decide : 0<3)
  rw [W.radix] at h₃
  change Nat.card (SimsReadLayer G 3)=2^P.height 3 at h₃
  have hcard : Nat.card (SimsOrdinaryLayer G 2)=2^P.height 3 :=
    (Nat.card_congr (simsWeightFactorEquivStrip G 3).toEquiv).trans h₃
  have hsize : 1≤P.height 3 := by
    by_contra! hn
    rw [show P.height 3=0 by omega,pow_zero] at hcard
    omega
  have hb : j≤P.breadth 2 := by
    by_cases he : x=0
    · have h₁ := P.binaryFirst_of_zero_firstExcess he
      have he' : P.height 1≤d := by change P.height 1-d=0 at he; omega
      have ht := hbinary he'
      have hbig : 2≤P.height 3 := by
        by_contra! hh
        have hut := Nat.pow_le_pow_right (by decide : 0<2) (show P.height 3≤1 by omega)
        omega
      by_contra! hn
      have hj' : j=2 := by dsimp only [j]; omega
      have := W.third_height_le_one_of_second_breadth h₁ (by omega)
      omega
    · have hj' : j=1 := by dsimp only [j]; omega
      have hi : 2 ∈ Finset.Ico 2 m := Finset.mem_Ico.mpr ⟨le_rfl,by omega⟩
      have ht := W.successor_le_breadth hi
      change P.height 3≤s*P.breadth 2 at ht
      by_contra! hn
      rw [show P.breadth 2=0 by omega,Nat.mul_zero] at ht
      omega
  have hi : 2 ∈ Finset.Ico 2 m := Finset.mem_Ico.mpr ⟨le_rfl,by omega⟩
  have hbB : P.breadth 2≤B := Finset.single_le_sum (f := P.breadth) (fun _ _ => Nat.zero_le _) hi
  refine ⟨⟨d,by omega⟩,⟨⟨m,by omega⟩,hc⟩,P,?_⟩
  by_cases hw : 96≤s ∧ r+4≤(s-1).choose 2
  · exact Or.inr ⟨W,Or.inr ⟨S,hcore,hsecond,hw.1,hw.2,Or.inl (show 5*z≤3*d by omega)⟩⟩
  have htri : s≤95 ∨ ¬r+4≤(s-1).choose 2 := by omega
  have hzR : (8192:ℝ)≤z := by exact_mod_cast hz
  have hrzR : (r:ℝ)≤z := by exact_mod_cast (show r≤z by omega)
  have hcoreR := finite_mixed_tail_core_cast htri
  have hs := finite_mixed_tail_core_fraction hzR (Nat.cast_nonneg s) hrzR hcoreR
  have hsd : s≤d := Nat.le_of_lt_succ P.2.2.1.isLt
  have hQ_eq : (Q:ℝ)=((d:ℝ)-s)*((d:ℝ)-s-1)/2 := by
    dsimp only [Q]
    rw [Nat.cast_choose_two,Nat.cast_sub hsd]
  have hq : (183/100:ℝ)*(z:ℝ)^2≤Q := by
    rw [hQ_eq]
    exact finite_small_third_outside_pairs hzR (by exact_mod_cast hlo) hs
  have hhiR : 100*(d:ℝ)≤207*z := by exact_mod_cast hhi
  have hraw := W.totalExponent_add_firstExcess_le_ordered hc
  change P.totalExponent+x*d.choose 2+r^2+Q*B≤z*d.choose 2+d*z+F*H+s*T+H^2 at hraw
  have hrawR := (Nat.cast_le (α := ℝ)).mpr hraw
  push_cast only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_choose_two] at hrawR
  refine Or.inl ⟨⟨W⟩,?_⟩
  apply two_excess_base_with_linear (z := (z:ℝ)) (d := (d:ℝ)) (by exact_mod_cast hm)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by exact_mod_cast hdz)
  by_cases hmany : 10≤B
  · have htail := W.finite_mixed_tail_charge hc hz htri
    change ((F*H+s*T+H^2:ℕ):ℝ)≤(1401/1000:ℝ)*(z:ℝ)^2*B at htail
    push_cast only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow] at htail
    have hp := finite_small_third_high_credit (Nat.cast_nonneg z) (Nat.cast_nonneg d)
      hhiR (by exact_mod_cast hmany) hq htail
    have hxD := Nat.cast_nonneg (α := ℝ) (x*d.choose 2)
    push_cast only [Nat.cast_mul,Nat.cast_choose_two] at hxD
    nlinarith only [hrawR,hp,hxD,sq_nonneg (r:ℝ),Nat.cast_nonneg (α := ℝ) m]
  have hshort := third_tail_shortfall W hc h₂ h₃rad hj hb (show B≤9 by omega)
  have htriR : (s:ℝ)≤95 ∨ (96≤(s:ℝ) ∧ (s:ℝ)^2≤2*(r:ℝ)+3*s+4) := by
    by_cases h : s≤95
    · exact Or.inl (by exact_mod_cast h)
    exact Or.inr ⟨by exact_mod_cast (show 96≤s by omega),hcoreR.resolve_left (fun h' => h (by exact_mod_cast h'))⟩
  have hfan := (Nat.cast_le (α := ℝ)).mpr P.sites.three_mul_card_mixed_le
  push_cast only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,Nat.cast_choose_two] at hfan
  have hfan' : 3*(F:ℝ)≤((s:ℝ)+1)*s*((s:ℝ)-1) := by dsimp only [F,s]; nlinarith only [hfan]
  have hT := (Nat.le_div_iff_mul_le (by decide : 0<2)).mp (simsHigherHeightPairs_le_half P.height m)
  change T*2≤H^2 at hT
  have hxj : (x:ℝ)+j=2 := by exact_mod_cast (show x+j=2 by dsimp only [j]; omega)
  have hoR : (x:ℝ)+r+H=z := by exact_mod_cast horder
  have hTR : 2*(T:ℝ)≤(H:ℝ)^2 := by exact_mod_cast (show 2*T≤H^2 by omega)
  have hp := finite_small_third_low_credit (B := (B:ℝ)) hjR hzR hhiR
    (Nat.cast_nonneg s) hs (Nat.cast_nonneg r) (Nat.cast_nonneg F) (Nat.cast_nonneg H)
    (by linarith only [hoR,hxj]) (by exact_mod_cast (show j≤B by omega))
    (by exact_mod_cast (show B≤9 by omega)) htriR hfan' hshort
    hTR (by simpa only [hQ_eq] using hq)
  rw [← hQ_eq] at hp
  have hmul := congrArg (fun a : ℝ => a*((d:ℝ)*(d-1)/2)) hxj
  nlinarith only [hrawR,hp,hmul,Nat.cast_nonneg (α := ℝ) m]

theorem hasSimsLogProfile_of_wide_finite_third_rank {m : ℕ} {G : FiniteGrp.{0}}
    (hG : Nat.card G=2^m) (hz : 65536≤m-Group.rank G)
    (hlo : 79*(m-Group.rank G)≤40*Group.rank G)
    (hhi : 40*Group.rank G≤81*(m-Group.rank G))
    (hA : (Nat.card (Abelianization G)).log2≤Group.rank G+1)
    (hthird : 2≤Nat.card (SimsOrdinaryLayer G 2))
    (hbinary : (Nat.card (Abelianization G)).log2≤Group.rank G → 4≤Nat.card (SimsOrdinaryLayer G 2)) : HasSimsLogProfile m G := by
  exact hasSimsLogProfile_of_small_finite_third_rank hG (by omega) (by omega) (by omega) hA hthird hbinary

theorem hasSimsLogProfile_of_finite_third_rank {m : ℕ} {G : FiniteGrp.{0}}
    (hG : Nat.card G=2^m) (hz : 65536≤m-Group.rank G)
    (hlo : 199*(m-Group.rank G)≤100*Group.rank G)
    (hhi : 100*Group.rank G≤201*(m-Group.rank G))
    (hA : (Nat.card (Abelianization G)).log2≤Group.rank G+1)
    (hthird : 2≤Nat.card (SimsOrdinaryLayer G 2))
    (hbinary : (Nat.card (Abelianization G)).log2≤Group.rank G → 4≤Nat.card (SimsOrdinaryLayer G 2)) : HasSimsLogProfile m G := by
  exact hasSimsLogProfile_of_wide_finite_third_rank hG hz (by omega) (by omega) hA hthird hbinary

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.hasSimsLogProfile_of_small_finite_third_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.hasSimsLogProfile_of_small_finite_third_rank
