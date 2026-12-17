module

public import Erdos1160.HigmanNoncentralEightFullActionIntrinsic
public import Erdos1160.HigmanNoncentralEightRankTwoCount
public import Erdos1160.TwoGroupTable

import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Tactic.IntervalCases

/-!
# Finite counts for the order-eight full action with lower form of rank two
-/

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped BigOperators

namespace Erdos1160.Higman

open CyclicChartAttachment

/-- Full-action order-eight groups whose lower commutator form has rank two. -/
def HasNoncentralThirdLayerOrderEightFullActionRankTwo (G : FiniteGrp.{0}) : Prop :=
  HasNoncentralThirdLayerOrderEightFullAction G ∧ (center (SecondLayer G)).index = 4

private def fullActionEightRankTwoExponent (n d : ℕ) : ℕ :=
  let k := n - d - 3
  (k + 3) * (d * (d + 1) / 2) + 3 * k + 2 + 3 * (2 * k + (d - 2) * 2) -
    (2 * ((d - 2) * (d - 1) / 2) + (d - 2).choose 2)

set_option maxRecDepth 4096 in
private theorem fullActionEightRankTwoExponent_le (n : ℕ) (hn : 47 ≤ n) (hn' : n ≤ 51) :
    ∀ d : Fin (n + 1), 2 ≤ d.val → d.val + 5 ≤ n →
      fullActionEightRankTwoExponent n d.val ≤ twoGroupBound n / 4 - 174 := by
  interval_cases n <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem fullActionEightRankTwoExponent_255_le :
    ∀ d : Fin 256, 2 ≤ d.val → d.val + 5 ≤ 255 → fullActionEightRankTwoExponent 255 d.val ≤ 1195389 := by
  decide +kernel

private def FullActionEightRankTwoProfile (n d s : ℕ) (G : FiniteGrp.{0}) : Prop :=
  2 ≤ d ∧ d + 5 ≤ n ∧ HasFullActionRankTwoNoncentralEightChart d (n - d - 3) s G

private theorem gWith_fullActionEightRankTwo_le_of_exponents (n e : ℕ)
    (he : ∀ d : Fin (n + 1), 2 ≤ d.val → d.val + 5 ≤ n → fullActionEightRankTwoExponent n d.val ≤ e) :
    gWith HasNoncentralThirdLayerOrderEightFullActionRankTwo (2 ^ n) ≤ (n + 1) * (n + 1) * 2 ^ e := by
  let I := Fin (n + 1) × Fin (n + 1)
  let Q (i : I) := FullActionEightRankTwoProfile n i.1.val i.2.val
  have hcover (G : FiniteGrp.{0}) (hG : Nat.card G = 2 ^ n)
      (h : HasNoncentralThirdLayerOrderEightFullActionRankTwo G) : ∃ i, Q i G := by
    obtain ⟨d, k, p, s, hdk, hd, hpk, _, hs, _, hi, c, T, hT, _, _, _, hrec⟩ :=
      noncentralThirdLayerOrderEightFullAction_chart_cover_with_rank_two_recovery G hG h.1
    have hp : p = 1 := by
      have hpow : (2 : ℕ) ^ (2 * p) = 2 ^ 2 := hi.symm.trans h.2
      have h := Nat.pow_right_injective (by decide : 1 < 2) hpow
      omega
    subst p
    have hkn : n - d - 3 = k := by omega
    have hQ : FullActionEightRankTwoProfile n d s G :=
      ⟨hd, by omega, by rw [hkn]; exact ⟨c, ⟨hT, hrec rfl⟩, ⟨T⟩⟩⟩
    exact ⟨(⟨d, by omega⟩, ⟨s, by omega⟩), hQ⟩
  have hQ (i : I) : gWith (Q i) (2 ^ n) ≤ 2 ^ e := by
    let d := i.1.val
    let s := i.2.val
    by_cases hd : 2 ≤ d ∧ d + 5 ≤ n
    · let S := HasFullActionRankTwoNoncentralEightChart d (n - d - 3) s
      have ha : (3 + (n - d - 3)) + d = n := by omega
      have hk : 2 ≤ n - d - 3 := by omega
      have hchart : gWith S (2 ^ n) ≤ 2 ^ fullActionEightRankTwoExponent n d := by
        rw [← congrArg (fun a : ℕ => 2 ^ a) ha]
        exact gWith_fullActionRankTwoNoncentralEightChart_le hd.1 hk
      have hsub : gWith (Q i) (2 ^ n) ≤ gWith S (2 ^ n) := gWith_le_of_order_cover fun _ _ h => h.2.2
      exact hsub.trans (hchart.trans (Nat.pow_le_pow_right (by decide) (he i.1 hd.1 hd.2)))
    · have hfalse : Q i = fun _ => False := by
        funext G
        exact propext (iff_false_intro fun h => hd ⟨h.1, h.2.1⟩)
      rw [hfalse]
      simp [gWith]
  calc
    _ ≤ ∑ i, gWith (Q i) (2 ^ n) := gWith_le_sum_of_order_cover Q hcover
    _ ≤ ∑ _i : I, 2 ^ e := Finset.sum_le_sum fun i _ => hQ i
    _ = _ := by
      simp only [I, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
      rfl

/-- Rank-two full-action groups fit each of the first five rows with 162 bits reserved. -/
theorem gWith_noncentralThirdLayerOrderEightFullActionRankTwo_le_finite (n : ℕ) (hn : 47 ≤ n) (hn' : n ≤ 51) :
    gWith HasNoncentralThirdLayerOrderEightFullActionRankTwo (2 ^ n) ≤ 2 ^ (twoGroupBound n / 4 - 162) := by
  let u := twoGroupBound n / 4
  have hu : 174 ≤ u := by dsimp [u]; interval_cases n <;> decide +kernel
  have hs : (n + 1) * (n + 1) ≤ 2 ^ 12 := by interval_cases n <;> decide +kernel
  calc
    _ ≤ (n + 1) * (n + 1) * 2 ^ (u - 174) :=
      gWith_fullActionEightRankTwo_le_of_exponents _ _ (fullActionEightRankTwoExponent_le n hn hn')
    _ ≤ 2 ^ 12 * 2 ^ (u - 174) := Nat.mul_le_mul_right _ hs
    _ = _ := by
      change _ = 2 ^ (u - 162)
      rw [← pow_add, show 12 + (u - 174) = u - 162 by omega]

/-- The rank-two full-action family also fits row 255 without restricting the generating rank. -/
theorem gWith_noncentralThirdLayerOrderEightFullActionRankTwo_le_row255 :
    gWith HasNoncentralThirdLayerOrderEightFullActionRankTwo (2 ^ 255) ≤ 2 ^ 1195405 := by
  have h := gWith_fullActionEightRankTwo_le_of_exponents 255 1195389 fullActionEightRankTwoExponent_255_le
  rw [show (255 + 1) * (255 + 1) = (2 : ℕ) ^ 16 by decide, ← pow_add,
    show 16 + 1195389 = 1195405 by decide] at h
  exact h

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_noncentralThirdLayerOrderEightFullActionRankTwo_le_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_noncentralThirdLayerOrderEightFullActionRankTwo_le_finite

/-- info: 'Erdos1160.Higman.gWith_noncentralThirdLayerOrderEightFullActionRankTwo_le_row255' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_noncentralThirdLayerOrderEightFullActionRankTwo_le_row255
