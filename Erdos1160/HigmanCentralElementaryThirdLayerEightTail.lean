module

public import Erdos1160.HigmanCentralThirdLayerEightScalarEffective
public import Erdos1160.HigmanCentralThirdLayerEightRankOneChart
public import Erdos1160.HigmanCentralThirdLayerEightRankOneProfiles

import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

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

/-- The order-eight family with all scalar actions of rank at most one
admits charts with two independent lower constraints. -/
theorem gWith_centralThirdLayerEightRankAtMostOne_le_effective (n : ℕ) (hn : 256 ≤ n) :
    (gWith (fun G => 2 ≤ Group.rank G ∧ HasCentralThirdLayerEightRankAtMostOne G) (2 ^ n) : ℝ) ≤
      (2 : ℝ) ^ (higmanExponent (n + 1) - n - 10) := by
  let Q (d k : ℕ) (G : FiniteGrp.{0}) := ∃ hk : 2 ≤ k, HasRankOneThreeScalarChart d hk G
  apply gWith_orderEightChartCover_le_effective n 2 _ Q
  · rintro G hG ⟨hRank, hp⟩
    obtain ⟨e, c, a, b₀, b₁, hc, ha, hb₀, hb₁, hb, hr, hfirst, hsecond⟩ :=
      exists_rankOneEightThirdLayer_functionals hp
    obtain ⟨d, k, hdk, hRankEq, hd, hk⟩ :=
      exists_eightLayer_dimensions_of_order hG (thirdLayer_card_of_three_coordinates e)
    obtain ⟨hk', hChart⟩ := exists_rankOneThreeScalarChart_of_pairing hd hk hp.1 e c hc hr
      a b₀ b₁ ha hb₀ hb₁ hb hfirst hsecond
    exact ⟨d, k, hdk, hRankEq.symm ▸ hRank, hk', hk', hChart⟩
  · intro d k hdk hd hk
    have hcover := gWith_le_of_order_cover (P := Q d k) (Q := HasRankOneThreeScalarChart d hk)
      (n := 2 ^ ((3 + k) + d)) (fun _ _ ⟨_, h⟩ => h)
    have hc := hcover.trans (gWith_rankOneThreeScalarChart_le hd hk)
    have hx := raw_order_eight_low_exponent_le_effective (a := 3 * (d + k)) hn hd hdk (by omega)
    let E := (k + 3) * (d * (d + 1) / 2) + 3 * k + 3 * (d + k) - (d - 2) ^ 2
    have hEA : (E : ℝ) ≤ orderEightChartExponent n := by
      dsimp [E, orderEightChartExponent]
      linarith only [hx]
    calc
      _ ≤ ((2 ^ E : ℕ) : ℝ) := by exact_mod_cast hc
      _ = (2 : ℝ) ^ (E : ℝ) := by rw [Nat.cast_pow, ← Real.rpow_natCast]; rfl
      _ ≤ (2 : ℝ) ^ orderEightChartExponent n :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hEA
      _ = 1 * (2 : ℝ) ^ orderEightChartExponent n := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
        (by positivity)

/-- All central elementary order-eight third layers with a noncentral
second layer fit the effective bound. -/
theorem gWith_noncentralSecondLayerAndCentralElementaryThirdLayerOrderEight_le_effective
    (n : ℕ) (hn : 256 ≤ n) :
    (gWith HasNoncentralSecondLayerAndCentralElementaryThirdLayerOrderEight (2 ^ n) : ℝ) ≤
      (2 : ℝ) ^ (higmanExponent (n + 1) - n - 8) := by
  let Q : Fin 3 → FiniteGrp.{0} → Prop :=
    ![HasCentralThirdLayerEightHighScalar, HasCentralThirdLayerEightMediumScalar,
      fun G => 2 ≤ Group.rank G ∧ HasCentralThirdLayerEightRankAtMostOne G]
  have hsum := gWith_le_sum_of_order_cover Q (n := 2 ^ n)
    (P := HasNoncentralSecondLayerAndCentralElementaryThirdLayerOrderEight) (fun _ _ h => by
      rcases centralElementaryThirdLayerOrderEight_cover h with hh | hm | h₁
      · exact ⟨0, hh⟩
      · exact ⟨1, hm⟩
      · exact ⟨2, two_le_rank_of_noncentral_secondLayer h.1, h₁⟩)
  let A := higmanExponent (n + 1) - n - 10
  have hb (i : Fin 3) : (gWith (Q i) (2 ^ n) : ℝ) ≤ (2 : ℝ) ^ A := by
    fin_cases i
    · exact gWith_centralThirdLayerEightHighScalar_le_effective n hn
    · exact gWith_centralThirdLayerEightMediumScalar_le_effective n hn
    · exact gWith_centralThirdLayerEightRankAtMostOne_le_effective n hn
  calc
    _ ≤ (↑(∑ i, gWith (Q i) (2 ^ n)) : ℝ) := by exact_mod_cast hsum
    _ = ∑ i, (gWith (Q i) (2 ^ n) : ℝ) := by push_cast; rfl
    _ ≤ ∑ _i : Fin 3, (2 : ℝ) ^ A := Finset.sum_le_sum fun i _ => hb i
    _ = 3 * (2 : ℝ) ^ A := by simp [nsmul_eq_mul]
    _ ≤ 4 * (2 : ℝ) ^ A := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = _ := by
      rw [show higmanExponent (n + 1) - (n : ℝ) - 8 = 2 + A by dsimp [A]; ring,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      norm_num

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_noncentralSecondLayerAndCentralElementaryThirdLayerOrderEight_le_effective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_noncentralSecondLayerAndCentralElementaryThirdLayerOrderEight_le_effective
