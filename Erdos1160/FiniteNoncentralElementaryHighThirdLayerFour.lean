module

public import Erdos1160.HigmanNoncentralElementaryFourHighAlternatingIntrinsic
public import Erdos1160.TwoGroupTable

import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Tactic.IntervalCases

/-!
# Finite counts with a high-rank elementary noncentral third layer of order four
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace Erdos1160.Higman

private def highAlternatingFourExponent (n d : ℕ) : ℕ :=
  let v := d - 1
  let w := n - d - 6
  (4 + w + 2) * ((v + 1) * (v + 1 + 1) / 2) + (v + 1) * (4 + w) + 2 * (4 + w) -
    4 * (v * (v + 1) / 2)

set_option maxRecDepth 4096 in
private theorem highAlternatingFourExponent_le (n : ℕ) (hn : 47 ≤ n) (hn' : n ≤ 51) :
    ∀ d : Fin (n + 1), 1 ≤ d.val → d.val + 6 ≤ n → highAlternatingFourExponent n d.val ≤ twoGroupBound n / 4 - 480 := by
  interval_cases n <;> decide +kernel

private def HighAlternatingFourProfile (n d s : ℕ) (G : FiniteGrp.{0}) : Prop :=
  1 ≤ d ∧ d + 6 ≤ n ∧ HasHighAlternatingNoncentralFourChart (d := d - 1) (k := n - d - 6) s G

/-- The groups in the high-rank elementary case fit every one of the first five rows. -/
theorem gWith_noncentralElementaryThirdLayerOrderFourHighRank_le_finite (n : ℕ) (hn : 47 ≤ n) (hn' : n ≤ 51) :
    gWith HasNoncentralElementaryThirdLayerOrderFourHighRank (2 ^ n) ≤ 2 ^ (twoGroupBound n / 4 - 468) := by
  let I := Fin (n + 1) × Fin (n + 1)
  let Q (i : I) := HighAlternatingFourProfile n i.1.val i.2.val
  have hcover (G : FiniteGrp.{0}) (hG : Nat.card G = 2 ^ n)
      (h : HasNoncentralElementaryThirdLayerOrderFourHighRank G) : ∃ i, Q i G := by
    obtain ⟨d, k, s, hdk, _, hs, hchart⟩ := noncentralElementaryThirdLayerOrderFourHighRank_chart_cover G hG h
    have hd : d + 1 < n + 1 := by omega
    have hsn : s < n + 1 := by omega
    have hd' : d + 1 - 1 = d := by omega
    have hk' : n - (d + 1) - 6 = k := by omega
    refine ⟨(⟨d + 1, hd⟩, ⟨s, hsn⟩), (show 1 ≤ d + 1 by omega), (show d + 1 + 6 ≤ n by omega), ?_⟩
    simpa only [hd', hk'] using hchart
  let u := twoGroupBound n / 4
  have hQ (i : I) : gWith (Q i) (2 ^ n) ≤ 2 ^ (u - 480) := by
    by_cases hd : 1 ≤ i.1.val ∧ i.1.val + 6 ≤ n
    · let d := i.1.val
      let S := HasHighAlternatingNoncentralFourChart (d := d - 1) (k := n - d - 6) i.2.val
      have ha : (2 + (4 + (n - d - 6))) + (d - 1 + 1) = n := by dsimp [d]; omega
      have hchart : gWith S (2 ^ n) ≤ 2 ^ highAlternatingFourExponent n d := by
        rw [← congrArg (fun a : ℕ => 2 ^ a) ha]
        exact gWith_highAlternatingNoncentralFourChart_le (d := d - 1) (k := n - d - 6) i.2.val
      have hsub : gWith (Q i) (2 ^ n) ≤ gWith S (2 ^ n) := gWith_le_of_order_cover fun _ _ h => h.2.2
      exact hsub.trans (hchart.trans (Nat.pow_le_pow_right (by decide)
        (highAlternatingFourExponent_le n hn hn' i.1 hd.1 hd.2)))
    · have hfalse : Q i = fun _ => False := by
        funext G
        exact propext (iff_false_intro fun h => hd ⟨h.1, h.2.1⟩)
      rw [hfalse]
      simp [gWith]
  have hu : 480 ≤ u := by
    dsimp [u]
    interval_cases n <;> decide +kernel
  have hs : (n + 1) * (n + 1) ≤ 2 ^ 12 := by interval_cases n <;> decide +kernel
  calc
    _ ≤ ∑ i, gWith (Q i) (2 ^ n) := gWith_le_sum_of_order_cover Q hcover
    _ ≤ ∑ _i : I, 2 ^ (u - 480) := Finset.sum_le_sum fun i _ => hQ i
    _ = (n + 1) * (n + 1) * 2 ^ (u - 480) := by
      simp only [I, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
      rfl
    _ ≤ 2 ^ 12 * 2 ^ (u - 480) := Nat.mul_le_mul_right _ hs
    _ = _ := by
      change _ = 2 ^ (u - 468)
      have hshift : 12 + (u - 480) = u - 468 := by omega
      rw [← pow_add, hshift]

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_noncentralElementaryThirdLayerOrderFourHighRank_le_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_noncentralElementaryThirdLayerOrderFourHighRank_le_finite
