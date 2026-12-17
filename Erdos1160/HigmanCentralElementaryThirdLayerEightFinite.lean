module

public import Erdos1160.HigmanCentralThirdLayerEightHighFinite
public import Erdos1160.HigmanCentralThirdLayerEightMediumRankTwo
public import Erdos1160.HigmanCentralThirdLayerEightRankOneFinite

import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Tactic.FinCases

@[expose] public section

set_option autoImplicit false

open Subgroup

namespace Erdos1160.Higman

private theorem two_le_rank_of_noncentral_secondLayer {G : FiniteGrp.{0}}
    (h : ¬ exponentTwoLayer (⊤ : Subgroup G) ≤ center G) : 2 ≤ Group.rank G := by
  by_contra! hr
  obtain ⟨S, hS, hgen⟩ := Group.rank_spec G
  obtain ⟨a, ha⟩ := Finset.card_le_one_iff_subset_singleton.mp (hS.trans_le (by omega))
  have hz : zpowers a = ⊤ := by
    apply top_unique
    rw [← hgen, closure_le]
    intro y hy
    rw [Finset.mem_singleton.mp (ha hy)]
    exact mem_zpowers a
  let : IsCyclic G := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨a, hz⟩
  let : CommGroup G := IsCyclic.commGroup
  apply h
  intro x _
  exact mem_center_iff.mpr (fun g => mul_comm g x)

/-- The actual finite-row count for the groups with noncentral second layer
and central elementary third layer of order eight. -/
theorem gWith_noncentralSecondLayerAndCentralElementaryThirdLayerOrderEight_le_finite
    (n : ℕ) (hn : 47 ≤ n) (hn' : n ≤ 51) :
    gWith HasNoncentralSecondLayerAndCentralElementaryThirdLayerOrderEight (2 ^ n) ≤
      2 ^ (twoGroupBound n / 4 - 5) := by
  let Q : Fin 4 → FiniteGrp.{0} → Prop :=
    ![HasCentralThirdLayerEightMediumScalarRank 2, HasCentralThirdLayerEightMediumScalarRank 3,
      HasCentralThirdLayerEightHighScalar, fun G => 2 ≤ Group.rank G ∧ HasCentralThirdLayerEightRankAtMostOne G]
  have hsum := gWith_le_sum_of_order_cover Q (n := 2 ^ n)
      (P := HasNoncentralSecondLayerAndCentralElementaryThirdLayerOrderEight) (fun _ _ h => by
    rcases centralElementaryThirdLayerOrderEight_cover h with hhigh | hmed | hlow
    · exact ⟨2, hhigh⟩
    · rcases mediumScalarEightThirdLayer_rank_cover hmed with htwo | hthree
      · exact ⟨0, htwo⟩
      · exact ⟨1, hthree⟩
    · exact ⟨3, two_le_rank_of_noncentral_secondLayer h.1, hlow⟩)
  let B := twoGroupBound n / 4
  have hB : 8 ≤ B := by
    have h : ∀ a : Fin 52, 47 ≤ a.val → 8 ≤ twoGroupBound a.val / 4 := by decide +kernel
    exact h ⟨n, by omega⟩ hn
  have hthree : gWith (Q 1) (2 ^ n) ≤ 2 ^ (B - 8) :=
    (gWith_centralThirdLayerEightMediumScalarRankThree_le_finite hn hn').trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hhigh : gWith (Q 2) (2 ^ n) ≤ 2 ^ (B - 8) :=
    (gWith_centralThirdLayerEightHighScalar_le_finite hn hn').trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hlow : gWith (Q 3) (2 ^ n) ≤ 2 ^ (B - 8) :=
    (gWith_centralThirdLayerEightRankAtMostOne_le_finite_rows n hn hn').trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hb : (2 : ℕ) ^ (B - 6) = 4 * 2 ^ (B - 8) := by
    rw [show B - 6 = 2 + (B - 8) by omega, pow_add]
    rfl
  have hfinal : (2 : ℕ) ^ (B - 5) = 8 * 2 ^ (B - 8) := by
    rw [show B - 5 = 3 + (B - 8) by omega, pow_add]
    rfl
  have hs : (∑ i, gWith (Q i) (2 ^ n)) ≤ 2 ^ (B - 5) := by
    rw [Fin.sum_univ_four]
    have htwo : gWith (Q 0) (2 ^ n) ≤ 2 ^ (B - 6) :=
      gWith_centralThirdLayerEightMediumScalarRankTwo_le_finite hn hn'
    rw [hb] at htwo
    rw [hfinal]
    omega
  exact hsum.trans hs

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_noncentralSecondLayerAndCentralElementaryThirdLayerOrderEight_le_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_noncentralSecondLayerAndCentralElementaryThirdLayerOrderEight_le_finite
