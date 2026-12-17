module

public import Erdos1160.HigmanSimsFiniteSingletonCharts
import all Erdos1160.HigmanSimsBreadthTwoCover
import all Erdos1160.HigmanSimsFiniteMixedTailCharts

/-! # Cutoff-four coverage at rank complement 8192 -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- At breadth at most two, a singleton third layer leaves either the counted
double fourth layer or a fourth layer that pays for its own Jacobi count. -/
theorem SimsOuterProfile.Witness.finite_breadthTwo_cover {m d c : ℕ}
    {P : SimsOuterProfile m d c} {G : FiniteGrp.{0}} [Group.IsNilpotent G] (W : P.Witness G)
    (hcard : Nat.card G=2^m) (hc : 3≤c) (h₁ : ∀ j, P.radixExponent 1 j=1)
    (ht : P.height 3=1) (hb : P.totalBreadth≤2)
    (hz : 8192≤m-d) (hlo : 19*(m-d)≤10*d) (hhi : 10*d≤21*(m-d))
    (htri : P.coreSize≤95 ∨ ¬P.layout.layerSize 2+4≤(P.coreSize-1).choose 2)
    (hG : NonabelianMiddleRankFamily m G) :
    HasSimsSmallCoreDoubleFourth m G ∨ HasSimsFourthHeightAtFour m G := by
  let z := m-d
  let r := P.layout.layerSize 2
  let s := P.coreSize
  let H := P.tailHeight
  have h₂ := W.second_radix_one_of_binaryFirst h₁
  have hsum := P.sum_height_ge_three h₁ h₂
  change H=m-d-r at hsum
  have hr : r≤z := SimsOuterProfile.Witness.secondRank_le_orderComplement hc h₁ h₂
  have hshort := W.finite_singleton_tail hc ht
  change H≤s*(P.totalBreadth-1)+1 at hshort
  have hH : H≤s+1 := by
    have h := Nat.mul_le_mul_left s (show P.totalBreadth-1≤1 by omega)
    rw [Nat.mul_one] at h
    omega
  have hfrac := finite_mixed_tail_core_fraction (s := (s:ℝ)) (z := (z:ℝ)) (r := (r:ℝ))
    (by exact_mod_cast hz) (Nat.cast_nonneg s) (by exact_mod_cast hr) (finite_mixed_tail_core_cast htri)
  have hfrac' : 62*(s+2)≤z := by
    have h : (62:ℝ)*((s:ℝ)+2)≤z := by linarith only [hfrac]
    exact_mod_cast h
  have hpaid : 32*(m-d-r)≤m-d := by dsimp only [z] at *; omega
  have hsmall : 2*s≤m-d+8 := by dsimp only [z] at *; omega
  have hw (i : Fin P.size) : P.layout.weight i≤4 := by
    have h := W.weight_le_two_add_totalBreadth i
    omega
  let Q := W.atCutoff hw
  let V := W.witnessAtCutoff hw
  have hcut := cutoffFour_sum (Q := Q) h₁ h₂
  change P.height 3+P.height 4=m-d-r at hcut
  have hthree := W.three_le_higherHeight_of_middleRank hcard hc h₁ hG
  change 3≤m-d-r at hthree
  by_cases he : P.height 4=2
  · exact Or.inl ⟨d,Q,V,⟨h₁,h₂,ht,he⟩,by omega,hlo,hhi,hsmall⟩
  · exact Or.inr ⟨d,Q,⟨V⟩,h₁,ht,by change 3≤P.height 4; omega,by omega,hlo,hhi,hsmall,hpaid⟩

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.SimsOuterProfile.Witness.finite_breadthTwo_cover' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.SimsOuterProfile.Witness.finite_breadthTwo_cover
