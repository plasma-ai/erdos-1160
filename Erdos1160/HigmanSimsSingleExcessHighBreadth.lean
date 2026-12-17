module

public import Erdos1160.HigmanSimsSingleExcessBreadthBudget
public import Erdos1160.HigmanSimsOrderedFirstExcess
import all Erdos1160.HigmanSimsSingleExcessBreadthBudget
import all Erdos1160.HigmanSimsOrderedMixedWindow
import all Erdos1160.HigmanSimsFirstHeightBudget

/-!
# High ordinary breadth with positive abelianization excess
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

variable {m d c : ℕ} {P : SimsOuterProfile m d c} {G : Type} [Group G] [Finite G]
  [Group.IsNilpotent G] (W : P.Witness G)

include W in
/-- Ordered mixed sites use at most 27/20 times the squared rank complement per unit of breadth. -/
theorem SimsOuterProfile.Witness.ordered_mixed_cost_from_nine_hundred_thousand (hc : 3 ≤ c) (hz : 900000 ≤ m-d)
    (horder : P.layout.layerSize 2+P.tailHeight ≤ m-d)
    (htri : P.coreSize ≤ 95 ∨ ¬ P.layout.layerSize 2+4 ≤ (P.coreSize-1).choose 2) :
    ((Nat.card P.sites.Mixed*P.tailHeight+P.coreSize*P.higherPairs:ℕ):ℝ) ≤
      (27/20:ℝ)*((m-d:ℕ):ℝ)^2*P.totalBreadth := by
  let z := m-d
  let r := P.layout.layerSize 2
  let s := P.coreSize
  let H := P.tailHeight
  let F := Nat.card P.sites.Mixed
  let T := P.higherPairs
  let B := P.totalBreadth
  have hz' : 900000 ≤ z := hz
  have hn : r+H≤z := horder
  have hHB : H ≤ s*B := by
    have h := Finset.sum_le_sum (s := Finset.Ico 2 c) (fun i hi => W.successor_le_breadth (i := i) hi)
    rw [← Finset.mul_sum,Finset.sum_Ico_add'] at h
    simpa only [H,s,B,SimsOuterProfile.tailHeight,SimsOuterProfile.totalBreadth,Nat.reduceAdd,
      Finset.Ico_add_one_right_eq_Icc] using h
  have hFle : F ≤ s*r := by
    dsimp only [F]; rw [P.sites.card_mixed]
    exact (Nat.sub_le _ _).trans ((Finset.card_le_univ _).trans_eq (by rw [Fintype.card_fin]; exact Nat.mul_comm _ _))
  change ((F*H+s*T:ℕ):ℝ) ≤ (27/20:ℝ)*(z:ℝ)^2*B
  by_cases hsp : 20*s^2 ≤ 27*z
  · have hK : r*H+T ≤ z*H := (height_pair_bounds (P := P) hc).2.2
    have hnum : F*H+s*T ≤ s^2*z*B := by
      nlinarith only [Nat.mul_le_mul_right H hFle,Nat.mul_le_mul_left s hK,
        Nat.mul_le_mul_left (s*z) hHB]
    have hbound : 20*(F*H+s*T)≤27*z^2*B := by
      nlinarith only [hnum,Nat.mul_le_mul_right (z*B) hsp]
    have hR := (Nat.cast_le (α := ℝ)).mpr hbound
    push_cast only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat] at hR ⊢
    linarith only [hR]
  · have hs : 1030 ≤ s := by
      by_contra! h
      have hh := Nat.pow_le_pow_left (show s≤1030 by omega) 2
      omega
    have hgap := htri.resolve_left (by change ¬ s ≤ 95; omega)
    change ¬ r+4 ≤ (s-1).choose 2 at hgap
    have hgap' : (s-1).choose 2 ≤ r+3 := by omega
    have htri' : s.choose 2 ≤ r+s+2 := by
      have hrec : s.choose 2=(s-1).choose 2+(s-1) := by
        conv_lhs => rw [show s=(s-1)+1 by omega]
        rw [Nat.choose_succ_succ' (s-1) 1,Nat.choose_one_right,Nat.add_comm]
      omega
    have hchoose : ((s.choose 2:ℕ):ℝ) ≤ r+s+2 := by exact_mod_cast htri'
    rw [Nat.cast_choose_two] at hchoose
    have hss : (s:ℝ)*(s+1) ≤ 2*r+4*(s+2) := by nlinarith only [hchoose]
    have hsmall : 512*(s+2) ≤ r+H := by
      have hs' : (1030:ℝ) ≤ s := by exact_mod_cast hs
      have hmul := mul_nonneg (sub_nonneg.mpr hs') (Nat.cast_nonneg (α := ℝ) s)
      have hreal : 512*((s:ℝ)+2) ≤ r := by nlinarith only [hs',hmul,hss]
      have hn' : 512*(s+2) ≤ r := by exact_mod_cast hreal
      omega
    have hfanNat : 3*F ≤ 2*(s+1)*(r+s+2) := P.sites.three_mul_card_mixed_le.trans
      (Nat.mul_le_mul_left _ htri')
    have hfan : 3*(F:ℝ) ≤ 2*((s:ℝ)+1)*(r+s+2) := by exact_mod_cast hfanNat
    have hT := (Nat.le_div_iff_mul_le (by decide : 0<2)).mp (simsHigherHeightPairs_le_half P.height c)
    change T*2 ≤ H^2 at hT
    have hT' : 2*(T:ℝ) ≤ (H:ℝ)^2 := by
      exact_mod_cast (show 2*T ≤ H^2 by omega)
    have hbounding := ordered_positive_cost (r := (r:ℝ)) (s := (s:ℝ)) (F := (F:ℝ)) (H := (H:ℝ))
      (T := (T:ℝ)) (B := (B:ℝ)) (z := ((r:ℝ)+H)) (by positivity) (by positivity) (by positivity)
      (by positivity) (by positivity) (by positivity) rfl (by exact_mod_cast hsmall) hss hfan
      (by exact_mod_cast hHB) hT'
    have hnR' : (r:ℝ)+H ≤ z := by exact_mod_cast hn
    have hres := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ r+H) hnR' 2)
      (Nat.cast_nonneg (α := ℝ) B)
    push_cast only [Nat.cast_add,Nat.cast_mul]
    nlinarith only [hbounding,hres,mul_nonneg (Nat.cast_nonneg (α := ℝ) r) (Nat.cast_nonneg (α := ℝ) H),
      Nat.cast_nonneg (α := ℝ) T]

include W in
/-- The ordered mixed-site estimate on the four-million rank-complement window. -/
theorem SimsOuterProfile.Witness.ordered_mixed_cost_of_triangular_complement (hc : 3 ≤ c) (hz : 4000000 ≤ m-d)
    (horder : P.layout.layerSize 2+P.tailHeight ≤ m-d)
    (htri : P.coreSize ≤ 95 ∨ ¬ P.layout.layerSize 2+4 ≤ (P.coreSize-1).choose 2) :
    ((Nat.card P.sites.Mixed*P.tailHeight+P.coreSize*P.higherPairs:ℕ):ℝ) ≤
      (27/20:ℝ)*((m-d:ℕ):ℝ)^2*P.totalBreadth :=
  W.ordered_mixed_cost_from_nine_hundred_thousand hc (by omega) horder htri

include W in
/-- Positive abelianization excess and high breadth give the raw quadratic margin. -/
theorem SimsOuterProfile.Witness.positiveExcess_exponent_le_of_highBreadth
    (hx : 1 ≤ P.firstExcess) (hc : 3 ≤ c)
    (hz : 1000000000000 ≤ m-d) (hlo : 199*(m-d) ≤ 100*d) (hhi : 100*d ≤ 201*(m-d))
    (htri : P.coreSize ≤ 95 ∨ ¬ P.layout.layerSize 2+4 ≤ (P.coreSize-1).choose 2)
    (hb : 37 ≤ P.totalBreadth) :
    (P.totalExponent:ℝ) ≤ (2/27:ℝ)*m^3-(5/2)*m^2 := by
  let z := m-d
  let r := P.layout.layerSize 2
  let s := P.coreSize
  let H := P.tailHeight
  let B := P.totalBreadth
  let D := d.choose 2
  let Q := (d-s).choose 2
  let F := Nat.card P.sites.Mixed
  let T := P.higherPairs
  have hsplit := first_excess_split (P := P) hc
  have hr : r ≤ P.height 2 := layerSize_le_height P 2
  have horder : r+H≤z := by dsimp only [z,H]; omega
  have hsq := simsCore_sq_le_three_mul_of_triangular_complement (by omega : 3072 ≤ z) (by omega : r≤z) htri
  have hsmall : 500000*s≤z := by
    by_cases hs : s ≤ 1500000
    · omega
    · have hmul := Nat.mul_le_mul_right s (by omega : 1500000 ≤ s)
      nlinarith only [hsq,hmul]
  have hordered := W.ordered_mixed_cost_of_triangular_complement hc (by omega) horder htri
  have hQ := singleExcess_outsidePairs hz hlo hsmall
  have hD := hQ.trans (Nat.mul_le_mul_left _ (Nat.choose_le_choose 2 (Nat.sub_le d s)))
  have hnat := W.totalExponent_add_firstExcess_le_ordered hc
  change P.totalExponent+P.firstExcess*D+r^2+Q*B ≤ z*D+d*z+F*H+s*T+H^2 at hnat
  have hcredit : D ≤ P.firstExcess*D := by simpa only [one_mul] using Nat.mul_le_mul_right D hx
  have hnat' : P.totalExponent+D+r^2+Q*B ≤ z*D+d*z+F*H+s*T+H^2 := by omega
  have hR := (Nat.cast_le (α := ℝ)).mpr hnat'
  push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow] at hR hordered
  change ((F:ℝ)*H+(s:ℝ)*T) ≤ (27/20:ℝ)*(z:ℝ)^2*B at hordered
  have hQr : 1975*(z:ℝ)^2 ≤ 1000*(Q:ℝ) := by exact_mod_cast hQ
  have hDr : 1975*(z:ℝ)^2 ≤ 1000*(D:ℝ) := by exact_mod_cast hD
  have hHr : (H:ℝ)^2 ≤ (z:ℝ)^2 := by exact_mod_cast (Nat.pow_le_pow_left (by omega : H≤z) 2)
  have hm : d+z=m := Nat.add_sub_of_le (by dsimp only [z] at horder; omega)
  have hmR : (d:ℝ)+z=m := by exact_mod_cast hm
  have hHi : 100*(d:ℝ) ≤ 201*z := by exact_mod_cast hhi
  have hcapM : (m:ℝ) ≤ (301/100)*(z:ℝ) := by linarith only [hmR,hHi]
  have hmSq := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) m) hcapM 2
  have hbase : (z:ℝ)*D+(d:ℝ)*z ≤ (2/27:ℝ)*(m:ℝ)^3 + (201/200)*(z:ℝ)^2 := by
    dsimp only [D]
    rw [Nat.cast_choose_two,← hmR]
    nlinarith only [mul_nonneg (sq_nonneg ((d:ℝ)-2*z)) (show 0≤4*(d:ℝ)+z by positivity),
      mul_le_mul_of_nonneg_right hHi (Nat.cast_nonneg (α := ℝ) z)]
  have hbR : (37:ℝ) ≤ B := by exact_mod_cast hb
  nlinarith only [hR,hordered,hDr,mul_le_mul_of_nonneg_right hQr (Nat.cast_nonneg (α := ℝ) B),
    hHr,hbase,hmSq,mul_le_mul_of_nonneg_right hbR (sq_nonneg (z:ℝ)),sq_nonneg (r:ℝ),sq_nonneg (z:ℝ)]

include W in
set_option linter.unusedVariables false in
/-- The raw Higman exponent counts single-excess profiles of breadth at
least thirty-seven without another class-sum allowance. -/
theorem SimsOuterProfile.Witness.singleExcess_exponent_le_of_highBreadth
    (hG : Nat.card G=2^m) (hd : Group.rank G=d) (hx : P.firstExcess=1) (hc : 3 ≤ c)
    (hz : 1000000000000 ≤ m-d) (hlo : 199*(m-d) ≤ 100*d) (hhi : 100*d ≤ 201*(m-d))
    (htri : P.coreSize ≤ 95 ∨ ¬ P.layout.layerSize 2+4 ≤ (P.coreSize-1).choose 2)
    (hb : 37 ≤ P.totalBreadth) :
    (P.totalExponent:ℝ) ≤ (2/27:ℝ)*m^3-(5/2)*m^2 := by
  exact W.positiveExcess_exponent_le_of_highBreadth (by omega) hc hz hlo hhi htri hb

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.SimsOuterProfile.Witness.positiveExcess_exponent_le_of_highBreadth' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.SimsOuterProfile.Witness.positiveExcess_exponent_le_of_highBreadth
