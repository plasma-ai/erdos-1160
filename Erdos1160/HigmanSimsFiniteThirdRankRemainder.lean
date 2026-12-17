module

public import Erdos1160.HigmanSimsFiniteThirdRankCharts
import all Erdos1160.HigmanSimsBreadthCutoff
import Erdos1160.HigmanSimsFiniteMixedTailCharts
import all Erdos1160.HigmanSimsFirstHeightBudget
import all Erdos1160.RefinedBounds

/-! # The third lower central factor in the finite critical rank interval -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

open Higman

/-- In the critical rank band a surviving group has binary abelianization
and a third lower central factor of order two. -/
theorem DeepOrdinaryThirdMiddleRankRemainder.small_critical_first_third {m : ℕ} {G : FiniteGrp.{0}}
    (h : DeepOrdinaryThirdMiddleRankRemainder m G) (hG : Nat.card G=2^m)
    (hz : 8192≤m-Group.rank G) (hlo : 193*(m-Group.rank G)≤100*Group.rank G)
    (hhi : 100*Group.rank G≤207*(m-Group.rank G)) :
    (Nat.card (Abelianization G)).log2=Group.rank G ∧ Nat.card (SimsOrdinaryLayer G 2)=2 := by
  let : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
  let a := (Nat.card (Abelianization G)).log2
  let d := Group.rank G
  let z := m-d
  change 8192≤z at hz
  change 193*z≤100*d at hlo
  change 100*d≤207*z at hhi
  have hc : 3≤m := by have hzm := Nat.sub_le m d; change z≤m at hzm; omega
  obtain ⟨_,⟨C⟩⟩ := exists_simsPrescribedChart (IsPGroup.of_card hG)
  obtain ⟨P,W,_,_,_,_,_⟩ := C.exists_outerProfile hG (d := d) rfl (C.weight_le_of_card hG)
  have ha : a=P.height 1 := by dsimp only [a]; rw [W.card_abelianization,Nat.log2_two_pow]
  have hle := layerSize_le_height P 1
  rw [P.2.1.property] at hle
  have hu : a≤d+1 := by
    by_contra! hlarge
    exact h.2.1 (hasSimsLogProfile_of_finite_upper_rank_tail hG hz
      (by change 17*z≤10*d; omega) (by change d≤5*z; omega) (Or.inr (show d+2≤a by omega)))
  have hpos : 0<P.height 3 := by
    by_contra! hn
    have ht : P.tailHeight=0 := by
      apply Finset.sum_eq_zero
      intro i hi
      by_contra! hne
      have hh := W.height_pos_of_higher (i := 3) (by decide) (Finset.mem_Icc.mp hi).1
        (Finset.mem_Icc.mp hi).2 (Nat.pos_of_ne_zero hne)
      omega
    have hs := W.card_ordinary_third hG hc
    rw [ht,pow_zero] at hs
    have hh := ((⊤ : Subgroup G).lowerCentralSeries 2).one_lt_card_iff_ne_bot.mpr h.2.2.1
    omega
  have h₃ := W.chart.actual.card_homogeneousLayer_eq_two_pow (by decide : 0<3)
  rw [W.radix] at h₃
  change Nat.card (SimsReadLayer G 3)=2^P.height 3 at h₃
  have hcard : Nat.card (SimsOrdinaryLayer G 2)=2^P.height 3 :=
    (Nat.card_congr (simsWeightFactorEquivStrip G 3).toEquiv).trans h₃
  have htwo : 2≤Nat.card (SimsOrdinaryLayer G 2) := by
    rw [hcard]
    exact Nat.pow_le_pow_right (by decide : 0<2) (show 1≤P.height 3 by omega)
  have heq : a=d := by
    by_contra! hne
    apply h.2.1 (hasSimsLogProfile_of_small_finite_third_rank hG hz hlo hhi hu htwo ?_)
    intro hab
    change a≤d at hab
    omega
  have ht : Nat.card (SimsOrdinaryLayer G 2)<4 := by
    by_contra! hn
    exact h.2.1 (hasSimsLogProfile_of_small_finite_third_rank hG hz hlo hhi hu htwo (fun _ => hn))
  have hone : P.height 3=1 := by
    by_contra! hne
    have hh := Nat.pow_le_pow_right (by decide : 0<2) (show 2≤P.height 3 by omega)
    omega
  exact ⟨heq,by rw [hcard,hone,pow_one]⟩

theorem DeepOrdinaryThirdMiddleRankRemainder.wide_critical_first_third {m : ℕ} {G : FiniteGrp.{0}}
    (h : DeepOrdinaryThirdMiddleRankRemainder m G) (hG : Nat.card G=2^m)
    (hz : 65536≤m-Group.rank G) (hlo : 79*(m-Group.rank G)≤40*Group.rank G)
    (hhi : 40*Group.rank G≤81*(m-Group.rank G)) :
    (Nat.card (Abelianization G)).log2=Group.rank G ∧ Nat.card (SimsOrdinaryLayer G 2)=2 := by
  exact h.small_critical_first_third hG (by omega) (by omega) (by omega)

theorem DeepOrdinaryThirdMiddleRankRemainder.critical_first_third {m : ℕ} {G : FiniteGrp.{0}}
    (h : DeepOrdinaryThirdMiddleRankRemainder m G) (hG : Nat.card G=2^m)
    (hz : 65536≤m-Group.rank G) (hlo : 199*(m-Group.rank G)≤100*Group.rank G)
    (hhi : 100*Group.rank G≤201*(m-Group.rank G)) :
    (Nat.card (Abelianization G)).log2=Group.rank G ∧ Nat.card (SimsOrdinaryLayer G 2)=2 := by
  exact h.wide_critical_first_third hG hz (by omega) (by omega)

/-- In the critical part of the finite interval only groups with binary
abelianization and third factor of order two need a coefficient-seven count. -/
def FiniteThirdRankMiddleRankRemainder (m : ℕ) (G : FiniteGrp.{0}) : Prop :=
  let d := Group.rank G
  let z := m-d
  FiniteMillionMiddleRankRemainder m G ∧ (65536≤z → 199*z≤100*d → 100*d≤201*z →
    (Nat.card (Abelianization G)).log2=d ∧ Nat.card (SimsOrdinaryLayer G 2)=2)

/-- The finite interval uses the same seven allowances after the third-factor exclusion. -/
theorem powerUpperBound_56_sixteen_of_finite_third_rank (hU : TwoGroupCountsBelow 256)
    (h : ∀ n, 256≤n → n<3152202 → (gWith (FiniteThirdRankMiddleRankRemainder n) (2^n):ℝ)
      ≤ 7*(2:ℝ)^(higmanExponent (n+1)-n)) : PowerUpperBound 56 16 := by
  apply powerUpperBound_56_sixteen_of_million_remainder hU
  intro n hn hu
  apply le_trans _ (h n hn hu)
  apply (Nat.cast_le (α := ℝ)).mpr (Higman.gWith_le_of_order_cover ?_)
  intro G hG hr
  have hd : DeepOrdinaryThirdMiddleRankRemainder n G := hr.1.1.1.1.1.1.1.1
  exact ⟨hr,hd.critical_first_third hG⟩

end Erdos1160

/-- info: 'Erdos1160.powerUpperBound_56_sixteen_of_finite_third_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.powerUpperBound_56_sixteen_of_finite_third_rank

/-- info: 'Erdos1160.DeepOrdinaryThirdMiddleRankRemainder.small_critical_first_third' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.DeepOrdinaryThirdMiddleRankRemainder.small_critical_first_third
