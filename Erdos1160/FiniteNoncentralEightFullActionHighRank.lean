module

public import Erdos1160.HigmanNoncentralEightFullActionIntrinsic
public import Erdos1160.TwoGroupTable

import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Tactic.IntervalCases

/-!
# Finite counts for the order-eight full action with a large lower form
-/

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped BigOperators

namespace Erdos1160.Higman

open CyclicChartAttachment

/-- The full conjugation action with lower commutator form of rank at least four. -/
def HasNoncentralThirdLayerOrderEightFullActionHighRank (G : FiniteGrp.{0}) : Prop :=
  HasNoncentralThirdLayerOrderEightFullAction G ∧ 16 ≤ (center (SecondLayer G)).index

private def fullActionEightHighExponent (n d p : ℕ) : ℕ :=
  let k := n - d - 3
  (k + 3) * (d * (d + 1) / 2) + 3 * k + 2 + 3 * (2 * k + (d - 2) * (2 * p)) -
    (2 * p) * ((d - 2) * (d - 1) / 2)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem fullActionEightHighExponent_le (n : ℕ) (hn : 47 ≤ n) (hn' : n ≤ 51) :
    ∀ d p : Fin (n + 1), 2 ≤ d.val → d.val + 3 ≤ n → 2 ≤ p.val → 2 * p.val ≤ n - d.val - 3 →
      fullActionEightHighExponent n d.val p.val ≤ twoGroupBound n / 4 - 436 := by
  interval_cases n <;> decide +kernel

private def FullActionEightHighProfile (n d p s : ℕ) (G : FiniteGrp.{0}) : Prop :=
  2 ≤ d ∧ d + 3 ≤ n ∧ 2 ≤ p ∧ 2 * p ≤ n - d - 3 ∧
    HasFullActionNonabelianNoncentralEightChart d (n - d - 3) p s G

/-- The full-action groups with a lower form of rank at least four fit every first-five row. -/
theorem gWith_noncentralThirdLayerOrderEightFullActionHighRank_le_finite (n : ℕ) (hn : 47 ≤ n) (hn' : n ≤ 51) :
    gWith HasNoncentralThirdLayerOrderEightFullActionHighRank (2 ^ n) ≤ 2 ^ (twoGroupBound n / 4 - 418) := by
  let I := Fin (n + 1) × Fin (n + 1) × Fin (n + 1)
  let Q (i : I) := FullActionEightHighProfile n i.1.val i.2.1.val i.2.2.val
  have hcover (G : FiniteGrp.{0}) (hG : Nat.card G = 2 ^ n)
      (h : HasNoncentralThirdLayerOrderEightFullActionHighRank G) : ∃ i, Q i G := by
    obtain ⟨d, k, p, s, hdk, hd, hpk, _, hs, _, hi, c, T, hT, _, _, _⟩ :=
      noncentralThirdLayerOrderEightFullAction_chart_cover_with_center_index G hG h.1
    have hp : 2 ≤ p := by
      have hle : 2 ^ 4 ≤ (2 : ℕ) ^ (2 * p) := by
        rw [← hi]
        exact h.2
      have h := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hle
      omega
    have hkn : n - d - 3 = k := by omega
    have hQ : FullActionEightHighProfile n d p s G :=
      ⟨hd, by omega, hp, by rw [hkn]; exact hpk, by rw [hkn]; exact ⟨c, hT, ⟨T⟩⟩⟩
    exact ⟨(⟨d, by omega⟩, ⟨p, by omega⟩, ⟨s, by omega⟩), hQ⟩
  let u := twoGroupBound n / 4
  have hQ (i : I) : gWith (Q i) (2 ^ n) ≤ 2 ^ (u - 436) := by
    let d := i.1.val
    let p := i.2.1.val
    let s := i.2.2.val
    by_cases hd : 2 ≤ d ∧ d + 3 ≤ n ∧ 2 ≤ p ∧ 2 * p ≤ n - d - 3
    · let S := HasFullActionNonabelianNoncentralEightChart d (n - d - 3) p s
      have ha : (3 + (n - d - 3)) + d = n := by omega
      have hchart : gWith S (2 ^ n) ≤ 2 ^ fullActionEightHighExponent n d p := by
        rw [← congrArg (fun a : ℕ => 2 ^ a) ha]
        exact gWith_fullActionNonabelianNoncentralEightChart_le hd.1 hd.2.2.2
      have hsub : gWith (Q i) (2 ^ n) ≤ gWith S (2 ^ n) := gWith_le_of_order_cover fun _ _ h => h.2.2.2.2
      exact hsub.trans (hchart.trans (Nat.pow_le_pow_right (by decide)
        (fullActionEightHighExponent_le n hn hn' i.1 i.2.1 hd.1 hd.2.1 hd.2.2.1 hd.2.2.2)))
    · have hfalse : Q i = fun _ => False := by
        funext G
        exact propext (iff_false_intro fun h => hd ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
      rw [hfalse]
      simp [gWith]
  have hu : 436 ≤ u := by
    dsimp [u]
    interval_cases n <;> decide +kernel
  have hs : (n + 1) * ((n + 1) * (n + 1)) ≤ 2 ^ 18 := by interval_cases n <;> decide +kernel
  calc
    _ ≤ ∑ i, gWith (Q i) (2 ^ n) := gWith_le_sum_of_order_cover Q hcover
    _ ≤ ∑ _i : I, 2 ^ (u - 436) := Finset.sum_le_sum fun i _ => hQ i
    _ = (n + 1) * ((n + 1) * (n + 1)) * 2 ^ (u - 436) := by
      simp only [I, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
      rfl
    _ ≤ 2 ^ 18 * 2 ^ (u - 436) := Nat.mul_le_mul_right _ hs
    _ = _ := by
      change _ = 2 ^ (u - 418)
      have hshift : 18 + (u - 436) = u - 418 := by omega
      rw [← pow_add, hshift]

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_noncentralThirdLayerOrderEightFullActionHighRank_le_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_noncentralThirdLayerOrderEightFullActionHighRank_le_finite
