module

public import Erdos1160.HigmanSimsFourthHeightRemainder
import all Erdos1160.HigmanSimsOrderedMixedWindow
import all Erdos1160.HigmanSimsRawBreadthPairs

/-!
# Higher height forced by a small total breadth
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

open Higman

/-- The ordered mixed budget counts all near-critical charts of breadth three
or four unless both the least core and the higher height are large. -/
theorem FourthHeightMiddleRankRemainder.nearCritical_height {m d c : ℕ}
    {P : SimsOuterProfile m d c} {G : FiniteGrp.{0}} [Group.IsNilpotent G]
    (h : FourthHeightMiddleRankRemainder m G) (W : P.Witness G) (S : SimsPrescribedFirstSecond G)
    (hcore : P.coreSize = S.flag.length) (hcard : Nat.card G = 2^m) (hc : 3 ≤ c) (hcm : c ≤ m)
    (h₁ : ∀ j, P.radixExponent 1 j = 1) (hz : 1048576 ≤ m-d)
    (hlo : 199*(m-d) ≤ 100*d) (hhi : 10*d ≤ 21*(m-d)) :
    let H := m-d-P.layout.layerSize 2
    let s := P.coreSize
    m-d < 4*s*(s+1) ∧
      ((P.totalBreadth = 3 ∧ 43*s < 20*H) ∨ (P.totalBreadth = 4 ∧ 18*s < 5*H)) := by
  let z := m-d
  let r := P.layout.layerSize 2
  let s := P.coreSize
  let H := z-r
  let B := P.totalBreadth
  let F := Nat.card P.sites.Mixed
  let T := P.higherPairs
  change z < 4*s*(s+1) ∧ ((B = 3 ∧ 43*s < 20*H) ∨ (B = 4 ∧ 18*s < 5*H))
  change 1048576 ≤ z at hz
  change 199*z ≤ 100*d at hlo
  have hB : B=3 ∨ B=4 := h.nearCritical_breadth W S hcore hcard hc hcm h₁ hz hlo hhi
  have h₂ := W.second_radix_one_of_binaryFirst h₁
  have hr : r ≤ z := SimsOuterProfile.Witness.secondRank_le_orderComplement hc h₁ h₂
  have hn : r+H=z := Nat.add_sub_of_le hr
  have hHB : H ≤ s*B := W.higherHeight_le_core_mul_totalBreadth h₁ h₂
  have hH4 : H ≤ 4*s := by
    rcases hB with hb | hb <;> rw [hb] at hHB <;> omega
  have hw : ¬ (96 ≤ s ∧ r+4 ≤ (s-1).choose 2) := by
    intro hw
    have hfit : 5*(m-d) ≤ 3*d := by dsimp only [z] at hlo; omega
    exact h.2.1 (Or.inr ⟨⟨d, by dsimp only [z] at hz; omega⟩, ⟨⟨c, by omega⟩, hc⟩, P, W, S,
      ⟨hfit, h₁, h₂, hw.1, hw.2⟩, hcore⟩)
  have hsq := simsCore_sq_le_three_mul_of_triangular_complement (by omega : 3072 ≤ z) hr
    (show s ≤ 95 ∨ ¬ r+4 ≤ (s-1).choose 2 by omega)
  have hsmall : 512*(s+2) ≤ z := by
    by_cases hs : s ≤ 1800
    · omega
    · have hprod := Nat.mul_le_mul_right s (show 1800 ≤ s by omega)
      nlinarith only [hprod,hsq,show 1800 ≤ s by omega]
  have hnear : 63*z ≤ 64*r := by omega
  have hz' : (1048576:ℝ) ≤ z := by exact_mod_cast hz
  have hz₀ : (0:ℝ) ≤ z := by positivity
  have hlo' : 199*(z:ℝ) ≤ 100*d := by exact_mod_cast hlo
  have hs' : 512*((s:ℝ)+2) ≤ z := by exact_mod_cast hsmall
  have hnear' : 63*(z:ℝ) ≤ 64*r := by exact_mod_cast hnear
  have hzr := mul_le_mul_of_nonneg_right hnear' hz₀
  have hQ : (79/40:ℝ)*(z:ℝ)^2 ≤ ((d-s).choose 2:ℕ) := by
    have hlow : (1988/1000:ℝ)*z ≤ (d:ℝ)-s := by linarith only [hs',hlo']
    have hprod := mul_le_mul hlow (sub_le_sub_right hlow 1)
      (show 0 ≤ (1988/1000:ℝ)*z-1 by linarith only [hz'])
      (show 0 ≤ (d:ℝ)-s by linarith only [hz',hlow])
    rw [Nat.cast_choose_two, Nat.cast_sub (show s ≤ d by omega)]
    nlinarith only [hprod,mul_nonneg (sub_nonneg.mpr hz') hz₀,hz']
  have hT : 2*T ≤ H^2 := twice_higherPairs_le h₁ h₂
  have hfail : ¬ (r+F)*H+(s+1)*T+4*z^2 ≤ z*r+(d-s).choose 2*B := by
    intro hbudget
    have hwindow : SimsOrderedMixedWindow P := ⟨hc,h₁,h₂,by omega,by omega,hhi,hbudget⟩
    exact h.2.2 (Or.inr (Or.inr (Or.inl ⟨d,c,P,⟨W⟩,hcm,hwindow⟩)))
  have hfail' : ¬ ((r:ℝ)+F)*H+((s:ℝ)+1)*T+4*(z:ℝ)^2 ≤ (z:ℝ)*r+((d-s).choose 2:ℕ)*B := by
    intro hb
    exact hfail (by exact_mod_cast hb)
  have hlarge : z < 4*s*(s+1) := by
    by_contra! hfit
    have hF : F ≤ s*r := by
      change Nat.card P.sites.Mixed ≤ s*r
      rw [P.sites.card_mixed]
      exact (Nat.sub_le _ _).trans ((Finset.card_le_univ _).trans_eq (by rw [Fintype.card_fin]; exact Nat.mul_comm _ _))
    have hfan : r+F ≤ (s+1)*z := by nlinarith only [hF,Nat.mul_le_mul_left s hr, hr]
    have hcost₁ : (r+F)*H ≤ z^2 := by
      nlinarith only [Nat.mul_le_mul hfan hH4, Nat.mul_le_mul_right z hfit]
    have hT' : T ≤ 2*z := by nlinarith only [hT,Nat.pow_le_pow_left hH4 2,hfit,Nat.zero_le s]
    have hcost₂ : (s+1)*T ≤ z^2 := by
      nlinarith only [Nat.mul_le_mul (show 2*(s+1) ≤ z by omega) hT']
    have hu : (79:ℝ)*(z:ℝ)^2 ≤ 40*((d-s).choose 2:ℕ) := by linarith only [hQ]
    have hu' : 79*z^2 ≤ 40*(d-s).choose 2 := by exact_mod_cast hu
    apply hfail
    rcases hB with hb | hb <;> rw [hb] <;>
      nlinarith only [hcost₁,hcost₂,hu',Nat.mul_le_mul_right z hnear]
  have hs : 96 ≤ s := by
    by_contra! hs
    have hbound := Nat.mul_le_mul (show 4*s ≤ 380 by omega) (show s+1 ≤ 96 by omega)
    omega
  have hgap : (s-1).choose 2 ≤ r+3 := by omega
  have htri : s.choose 2 ≤ r+s+2 := by
    have hrec : s.choose 2 = (s-1).choose 2+(s-1) := by
      conv_lhs => rw [show s=(s-1)+1 by omega]
      rw [Nat.choose_succ_succ' (s-1) 1,Nat.choose_one_right,Nat.add_comm]
    omega
  have hchoose : ((s.choose 2:ℕ):ℝ) ≤ r+s+2 := by exact_mod_cast htri
  rw [Nat.cast_choose_two] at hchoose
  have hss : (s:ℝ)*(s+1) ≤ 2*r+4*(s+2) := by nlinarith only [hchoose]
  have hfanNat : 3*F ≤ 2*(s+1)*(r+s+2) := P.sites.three_mul_card_mixed_le.trans (Nat.mul_le_mul_left _ htri)
  have hfan : 3*(F:ℝ) ≤ 2*((s:ℝ)+1)*(r+s+2) := by exact_mod_cast hfanNat
  have hcost (b : ℝ) (hb : 0 ≤ b) (hh : (H:ℝ) ≤ s*b) :=
    ordered_positive_cost (r := (r:ℝ)) (s := (s:ℝ)) (F := (F:ℝ)) (H := (H:ℝ))
      (T := (T:ℝ)) (B := b) (z := (z:ℝ)) (by positivity) (by positivity) (by positivity)
      (by positivity) hb hz₀ (by exact_mod_cast hn) hs' hss hfan hh (by exact_mod_cast hT)
  refine ⟨hlarge, ?_⟩
  rcases hB with hb | hb
  · refine Or.inl ⟨hb,?_⟩
    by_contra! hfit
    have hh : 20*(H:ℝ) ≤ 43*s := by exact_mod_cast hfit
    have hp := hcost (43/20) (by norm_num) (by linarith only [hh])
    apply hfail'
    rw [hb, Nat.cast_ofNat]
    nlinarith only [hp,hzr,hQ,sq_nonneg (z:ℝ)]
  · refine Or.inr ⟨hb,?_⟩
    by_contra! hfit
    have hh : 5*(H:ℝ) ≤ 18*s := by exact_mod_cast hfit
    have hp := hcost (18/5) (by norm_num) (by linarith only [hh])
    apply hfail'
    rw [hb, Nat.cast_ofNat]
    nlinarith only [hp,hzr,hQ,sq_nonneg (z:ℝ)]

end Erdos1160

/--
info: 'Erdos1160.FourthHeightMiddleRankRemainder.nearCritical_height' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.FourthHeightMiddleRankRemainder.nearCritical_height
