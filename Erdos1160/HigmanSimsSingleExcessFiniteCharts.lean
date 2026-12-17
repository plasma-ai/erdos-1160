module

public import Erdos1160.HigmanSimsTwoExcessRemainder
public import Erdos1160.HigmanSimsSingleExcessFiniteBudget
public import Erdos1160.HigmanSimsSingleExcessHighBreadth
import all Erdos1160.HigmanSimsSingleExcessBreadthBudget
import all Erdos1160.HigmanSimsFirstHeightBudget
import all Erdos1160.HigmanSimsThirdBreadthRank
import all Erdos1160.HigmanSimsShallowLeastCore
import all Erdos1160.HigmanSimsRawBreadthDepth
import all Erdos1160.RefinedBounds

/-! # Eliminating single-excess abelianizations at finite rank complements -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

open Higman

/-- The logarithmic census or an existing central-square exclusion counts every actual
single-excess group once the rank complement in the finite remainder reaches 1048576. -/
theorem DeepOrdinaryThirdMiddleRankRemainder.not_singleExcess_of_million_complement {m : ℕ} {G : FiniteGrp.{0}}
    (h : DeepOrdinaryThirdMiddleRankRemainder m G) (hG : Nat.card G=2^m)
    (hz : 1048576≤m-Group.rank G) : (Nat.card (Abelianization G)).log2≠Group.rank G+1 := by
  intro hA
  let : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
  let d := Group.rank G
  let z := m-d
  change 1048576≤z at hz
  have hpar : ParityMiddleRankRemainder m G := h.1.1
  have hfr : FrattiniMiddleRankRemainder m G := hpar.1
  have hmid := hpar.1.1.1.1.2.1
  have hdm : d≤m := by dsimp only [z] at hz; omega
  have hdhi : d≤5*z := by dsimp only [z,d]; omega
  have hdz : d+z=m := Nat.add_sub_of_le hdm
  have hm : 256≤m := by omega
  have hc : 3≤m := by omega
  obtain ⟨S,⟨C⟩⟩ := exists_simsPrescribedChart (IsPGroup.of_card hG)
  obtain ⟨P,W,hcore,_,_⟩ := C.exists_frattiniParityProfile S hG (d := d) rfl (C.weight_le_of_card hG)
  rw [W.card_abelianization,Nat.log2_two_pow] at hA
  change P.height 1=d+1 at hA
  have hx : P.firstExcess=1 := by change P.height 1-d=1; omega
  have hA' : Nat.card (Abelianization G)=2^(d+1) := by rw [W.card_abelianization,hA]
  obtain ⟨hlo,htri⟩ := hfr.singleExcess_rank_core W S hcore hG rfl hc le_rfl (by change 1048576≤z; omega) hA'
  change 5*z<3*d at hlo
  let r := P.layout.layerSize 2
  let s := P.coreSize
  let H := P.tailHeight
  let T := P.higherPairs
  let B := P.totalBreadth
  let Q := (d-s).choose 2
  let F := Nat.card P.sites.Mixed
  let E := P.totalExponent
  have h₂ := W.radix_one_of_single_firstExcess hG rfl hx (i := 2) le_rfl
  have h₃ := W.radix_one_of_single_firstExcess hG rfl hx (i := 3) (by decide)
  have h₂ht : P.height 2=r := by change (∑ j, P.radixExponent 2 j)=r; simp [h₂,r]
  have ho := first_excess_split (P := P) hc
  change d+P.firstExcess+P.height 2+H=m at ho
  have horder : 1+r+H=z := by omega
  have hBpos : 1≤B := by
    by_contra! he
    exact hfr.1.1.1.2.2.2.2 (W.exponentTwoLayer_le_center_of_zero_breadth hG h₂ hc (show B=0 by omega))
  have hs := simsCore_sq_le_three_mul_of_triangular_complement (show 3072≤z by omega) (show r≤z by omega) htri
  have hsz := finite_core_fraction_five_hundred (z := (z:ℝ)) (by exact_mod_cast (show 900000≤z by omega)) (Nat.cast_nonneg (α := ℝ) s) (by exact_mod_cast hs)
  have hzR : (900000:ℝ)≤z := by exact_mod_cast (show 900000≤z by omega)
  have hdzR : (d:ℝ)+z=m := by exact_mod_cast hdz
  have hsd : s≤d := Nat.le_of_lt_succ P.2.2.1.isLt
  have hQ : (Q:ℝ)=((d:ℝ)-s)*((d:ℝ)-s-1)/2 := by
    dsimp only [Q]; rw [Nat.cast_choose_two,Nat.cast_sub hsd]
  have hraw := W.totalExponent_add_firstExcess_le_ordered hc
  change E+P.firstExcess*d.choose 2+r^2+Q*B≤z*d.choose 2+d*z+F*H+s*T+H^2 at hraw
  rw [hx,Nat.one_mul] at hraw
  have hR := (Nat.cast_le (α := ℝ)).mpr hraw
  push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_choose_two] at hR
  have hord := W.ordered_mixed_cost_from_nine_hundred_thousand hc (by change 900000≤z; omega) (show r+H≤z by omega) htri
  change ((F*H+s*T:ℕ):ℝ)≤(27/20:ℝ)*(z:ℝ)^2*B at hord
  push_cast only [Nat.cast_mul,Nat.cast_add] at hord
  have hH := (Nat.cast_le (α := ℝ)).mpr (show H≤z by omega)
  have hHz : (H:ℝ)^2≤(z:ℝ)^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hH 2
  apply h.2.1
  refine ⟨⟨d,by omega⟩,⟨⟨m,by omega⟩,hc⟩,P,Or.inl ⟨⟨W⟩,?_⟩⟩
  by_cases hnear : 199*z≤100*d ∧ 100*d≤201*z
  · have hq : (197/100:ℝ)*(z:ℝ)^2≤Q := by
      rw [hQ]
      exact finite_near_outside_pairs_of_core_fraction hzR hsz (by exact_mod_cast hnear.1)
    apply two_excess_base_with_linear (z := (z:ℝ)) (d := (d:ℝ)) (by exact_mod_cast hm)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) hdzR
    change (E:ℝ)+(d:ℝ)*(d-1)≤(z:ℝ)*(d*(d-1)/2)+d*z+m
    by_cases hhigh : 7≤B
    · have hpaid := finite_high_breadth_credit (Nat.cast_nonneg (α := ℝ) z) (Nat.cast_nonneg (α := ℝ) d)
        (by exact_mod_cast hnear.2) (Nat.cast_nonneg H) hH (by exact_mod_cast hhigh) hq hord
      nlinarith only [hR,hpaid,sq_nonneg (r:ℝ),Nat.cast_nonneg (α := ℝ) m]
    have hi : 2 ∈ Finset.Ico 2 m := Finset.mem_Ico.mpr ⟨le_rfl,by omega⟩
    have hb₂ : P.breadth 2≤B := Finset.single_le_sum (f := P.breadth) (fun _ _ => Nat.zero_le _) hi
    have hp : 1≤P.breadth 2 := by
      by_contra! he
      have hz₃ : P.height 3=0 := by have ht := W.successor_le_breadth hi; simp_all
      have hzer : B=0 := by
        unfold B SimsOuterProfile.totalBreadth
        apply Finset.sum_eq_zero
        intro j hj
        rcases eq_or_lt_of_le (Finset.mem_Ico.mp hj).1 with rfl | hj'
        · omega
        · have hheight : P.height j=0 := by
            by_contra! hpos
            have ht := W.height_pos_of_higher (i := 3) (by decide) (by omega : 3≤j)
              (Finset.mem_Ico.mp hj).2.le (Nat.pos_of_ne_zero hpos)
            omega
          have ht := (P.sites.breadth_spec W.chart.actual (by omega : 0<j)).1
          rw [W.breadth _ (by omega),W.radix] at ht
          change P.breadth j≤P.height j at ht
          omega
      omega
    have hthird := W.third_height_le_of_elementary_second_third h₂ h₃
    have h63 : P.height 3≤63 := hthird.trans ((Nat.mul_le_mul_left 3
      (Nat.choose_le_choose 2 (by omega : P.breadth 2+1≤7))).trans_eq (by decide))
    have htail := tail_add_secondBreadth_le W hc
    change H+s*P.breadth 2≤s*B+P.height 3 at htail
    have hshort : (H:ℝ)≤(s:ℝ)*(B-1)+63 := by
      have hh : H+s≤s*B+63 := by have h₀ := Nat.mul_le_mul_left s hp; omega
      have hcast := (Nat.cast_le (α := ℝ)).mpr hh
      push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hcast
      linarith only [hcast]
    have hss : (s:ℝ)^2≤(201/100:ℝ)*z := by
      rcases htri with hsmall | ht
      · change s≤95 at hsmall
        have hh := Nat.pow_le_pow_left hsmall 2
        have hreal : (s:ℝ)^2≤9025 := by exact_mod_cast hh
        linarith only [hreal,hzR]
      · change ¬r+4≤(s-1).choose 2 at ht
        by_cases he : s=0
        · rw [he]; nlinarith only [hzR]
        have hnat : (s-1).choose 2≤r+3 := by omega
        have hh := (Nat.cast_le (α := ℝ)).mpr hnat
        push_cast only [Nat.cast_add,Nat.cast_ofNat] at hh
        rw [Nat.cast_choose_two,Nat.cast_sub (by omega : 1≤s),Nat.cast_one] at hh
        have hrR : (r:ℝ)≤z := by exact_mod_cast (show r≤z by omega)
        nlinarith only [hh,hsz,hzR,hrR]
    have hK := (height_pair_bounds (P := P) hc).2.2
    change r*H+T≤z*H at hK
    have hKK := (Nat.cast_le (α := ℝ)).mpr hK
    push_cast only [Nat.cast_add,Nat.cast_mul] at hKK
    have hpaid := finite_small_breadth_credit_of_core_fraction (B := (B:ℝ)) hzR (Nat.cast_nonneg (α := ℝ) d) (by exact_mod_cast hnear.2)
      (Nat.cast_nonneg s) hsz (Nat.cast_nonneg r) (Nat.cast_nonneg H) (by exact_mod_cast horder)
      (by exact_mod_cast hBpos) (by exact_mod_cast (show B≤6 by omega)) hss hshort hKK hq
    have hnat := W.totalExponent_add_firstExcess_le hc
    change E+P.firstExcess*d.choose 2+r^2+Q*B≤z*d.choose 2+d*z+s*(r*H+T)+H^2 at hnat
    rw [hx,Nat.one_mul] at hnat
    have hcost := (Nat.cast_le (α := ℝ)).mpr hnat
    push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_choose_two] at hcost
    nlinarith only [hcost,hpaid,Nat.cast_nonneg (α := ℝ) m]
  · have hq : (27/20:ℝ)*(z:ℝ)^2≤Q :=
      by rw [hQ]; exact finite_outside_pairs_of_core_fraction hzR hsz (by exact_mod_cast hlo.le)
    have hgap : (100:ℝ)*d≤199*z ∨ (201:ℝ)*z≤100*d := by
      rcases le_or_gt (100*d) (199*z) with hi | hi
      · exact Or.inl (by exact_mod_cast hi)
      · exact Or.inr (by exact_mod_cast (show 201*z≤100*d by omega))
    apply finite_log_off_band hzR (by exact_mod_cast hlo.le) (by exact_mod_cast hdhi) hdzR hgap
    have hb := mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg (α := ℝ) B)
    have hD : 0≤(d:ℝ)*(d-1)/2 := by
      have hd1 : 1≤d := by omega
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast hd1))) (by norm_num)
    nlinarith only [hR,hord,hb,hHz,hD,sq_nonneg (r:ℝ)]

/-- The single-excess exclusion on the four-million rank-complement window. -/
theorem DeepOrdinaryThirdMiddleRankRemainder.not_singleExcess {m : ℕ} {G : FiniteGrp.{0}}
    (h : DeepOrdinaryThirdMiddleRankRemainder m G) (hG : Nat.card G=2^m)
    (hz : 4000000≤m-Group.rank G) : (Nat.card (Abelianization G)).log2≠Group.rank G+1 :=
  h.not_singleExcess_of_million_complement hG (by omega)

end Erdos1160
