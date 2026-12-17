module

public import Erdos1160.HigmanCentralThirdLayerFourEffective
public import Erdos1160.HigmanCentralThirdLayerFourRankTwoEffective
public import Erdos1160.HigmanCentralThirdLayerFourRankOneResidual
public import Erdos1160.HigmanCentralThirdLayerFourSpanningRankOneEffective
public import Erdos1160.HigmanCentralThirdLayerFourLineRankOneEffective

import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160.Higman

/-- The second layer is noncentral and the third layer is central elementary
abelian of order four. -/
def HasNoncentralSecondLayerAndCentralElementaryThirdLayerOrderFour (G : FiniteGrp.{0}) : Prop :=
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let K := exponentTwoLayer R
  ¬ R ≤ center G ∧ K ≤ center G ∧ Nat.card K = 4 ∧ ∀ a ∈ K, a ^ 2 = 1

/-- The large, rank-two, spanning rank-one, and line-image rank-one
families cover every noncentral second layer with central elementary
third layer of order four. -/
theorem centralElementaryThirdLayerOrderFour_cover {G : FiniteGrp.{0}}
    (h : HasNoncentralSecondLayerAndCentralElementaryThirdLayerOrderFour G) :
    HasCentralThirdLayerFourLargeScalar G ∨ HasCentralThirdLayerFourRankTwo G ∨
      HasCentralThirdLayerFourSpanningRankOne G ∨ HasCentralThirdLayerFourLineRankOne G := by
  by_cases hlarge : HasCentralThirdLayerFourLargeScalar G
  · exact Or.inl hlarge
  by_cases htwo : HasCentralThirdLayerFourRankTwo G
  · exact Or.inr (Or.inl htwo)
  obtain ⟨hncent, hcent, hcard, hsq⟩ := h
  obtain ⟨e⟩ := exists_thirdLayer_binaryCoordinates_of_card_four hcard hsq
  obtain ⟨c, hc⟩ := exists_elementaryThirdLayer_commutator_pairing hcent e
  have hr := scalarRank_le_one_of_not_centralThirdLayerFour_branches hcent hlarge htwo e c hc
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
  let W := ExponentTwoLayerSpace R
  by_cases hs : Submodule.span (ZMod 2) (Set.range (fun p : W × V => c p.1 p.2)) = ⊤
  · exact Or.inr (Or.inr (Or.inl ⟨hcent, e, c, hc, hr, hs⟩))
  have hn : c ≠ 0 := by
    intro hz
    apply hncent
    intro y hy
    rw [mem_center_iff]
    intro x
    have hcomm : ⁅y, x⁆ = 1 := by
      simpa [hz] using (hc ⟨y, hy⟩ x).symm
    exact (commutatorElement_eq_one_iff_mul_comm.mp hcomm).symm
  exact Or.inr (Or.inr (Or.inr ⟨hcent, e, c, hc, hn, hr, hs⟩))

/-- All central elementary order-four third layers with a noncentral
second layer fit the effective bound. -/
theorem gWith_noncentralSecondLayerAndCentralElementaryThirdLayerOrderFour_le_effective
    (n : ℕ) (hn : 256 ≤ n) :
    (gWith HasNoncentralSecondLayerAndCentralElementaryThirdLayerOrderFour (2 ^ n) : ℝ) ≤
      (2 : ℝ) ^ (higmanExponent (n + 1) - n - 8) := by
  let Q : Fin 4 → FiniteGrp.{0} → Prop :=
    ![HasCentralThirdLayerFourLargeScalar, HasCentralThirdLayerFourRankTwo,
      HasCentralThirdLayerFourSpanningRankOne, HasCentralThirdLayerFourLineRankOne]
  have hsum := gWith_le_sum_of_order_cover Q (n := 2 ^ n)
    (P := HasNoncentralSecondLayerAndCentralElementaryThirdLayerOrderFour) (fun _ _ h => by
      rcases centralElementaryThirdLayerOrderFour_cover h with h | h | h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
      · exact ⟨3, h⟩)
  let A := higmanExponent (n + 1) - n - 10
  have hb (i : Fin 4) : (gWith (Q i) (2 ^ n) : ℝ) ≤ (2 : ℝ) ^ A := by
    fin_cases i
    · exact gWith_centralThirdLayerFourLargeScalar_le_effective n hn
    · exact gWith_centralThirdLayerFourRankTwo_le_effective n hn
    · exact gWith_centralThirdLayerFourSpanningRankOne_le_effective n hn
    · exact gWith_centralThirdLayerFourLineRankOne_le_effective n hn
  calc
    _ ≤ (↑(∑ i, gWith (Q i) (2 ^ n)) : ℝ) := by exact_mod_cast hsum
    _ = ∑ i, (gWith (Q i) (2 ^ n) : ℝ) := by push_cast; rfl
    _ ≤ ∑ _i : Fin 4, (2 : ℝ) ^ A := Finset.sum_le_sum fun i _ => hb i
    _ = 4 * (2 : ℝ) ^ A := by simp [nsmul_eq_mul]
    _ = _ := by
      rw [show higmanExponent (n + 1) - (n : ℝ) - 8 = 2 + A by dsimp [A]; ring,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      norm_num

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_noncentralSecondLayerAndCentralElementaryThirdLayerOrderFour_le_effective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_noncentralSecondLayerAndCentralElementaryThirdLayerOrderFour_le_effective
