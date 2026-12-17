module

public import Erdos1160.HigmanNoncentralCyclicThirdLayerTail
public import Erdos1160.TwoGroupTable

import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Tactic.IntervalCases

/-!
# Finite counts with a cyclic noncentral third layer of order four
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace Erdos1160.Higman

private def cyclicFourExponent (n d : ℕ) : ℕ :=
  let v := d - 1
  let w := n - d - 3
  (w + 1 + 2) * ((v + 1) * (v + 1 + 1) / 2) + 2 * (w + 1) + (w + 1 + v) -
    2 * v.choose 2

private def cyclicFourWeight (n d : ℕ) : ℕ :=
  if 2 ≤ d ∧ d + 3 ≤ n then
    d * 2 ^ (cyclicFourExponent n d - (twoGroupBound n / 4 - 20))
  else 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem sum_cyclicFourWeight_le (n : ℕ) (hn : 47 ≤ n) (hn' : n ≤ 51) :
    (∑ d : Fin (n + 1), cyclicFourWeight n d.val) ≤ 2 ^ 14 := by
  interval_cases n <;> decide +kernel

private def CyclicFourProfile (n d : ℕ) (G : FiniteGrp.{0}) : Prop :=
  2 ≤ d ∧ d + 3 ≤ n ∧
    ∃ r : Fin d, HasNoncentralCyclicFourChart (d := d - 1) (k := n - d - 3) r.val G

private theorem gWith_cyclicFourProfile_le (n d : ℕ) :
    gWith (CyclicFourProfile n d) (2 ^ n) ≤
      2 ^ (twoGroupBound n / 4 - 20) * cyclicFourWeight n d := by
  by_cases hd : 2 ≤ d ∧ d + 3 ≤ n
  · let Q (r : Fin d) := HasNoncentralCyclicFourChart (d := d - 1) (k := n - d - 3) r.val
    have hn : (2 + (n - d - 3 + 1)) + (d - 1 + 1) = n := by omega
    have hr (r : Fin d) : gWith (Q r) (2 ^ n) ≤ 2 ^ cyclicFourExponent n d := by
      rw [← congrArg (fun a : ℕ => 2 ^ a) hn]
      exact gWith_noncentralCyclicFourChart_le_exact (d := d - 1) (k := n - d - 3) r.val
    have he : cyclicFourExponent n d ≤
        (twoGroupBound n / 4 - 20) + (cyclicFourExponent n d - (twoGroupBound n / 4 - 20)) := by omega
    calc
      _ ≤ ∑ r, gWith (Q r) (2 ^ n) :=
        gWith_le_sum_of_order_cover Q (P := CyclicFourProfile n d) (fun _ _ h => h.2.2)
      _ ≤ ∑ _r : Fin d, 2 ^ cyclicFourExponent n d := Finset.sum_le_sum fun r _ => hr r
      _ = d * 2 ^ cyclicFourExponent n d := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rfl
      _ ≤ 2 ^ (twoGroupBound n / 4 - 20) * cyclicFourWeight n d := by
        rw [cyclicFourWeight, ite_eq_left hd, mul_left_comm, ← pow_add]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) he)
  · have hfalse : CyclicFourProfile n d = fun _ => False := by
      funext G
      exact propext (iff_false_intro fun h => hd ⟨h.1, h.2.1⟩)
    rw [hfalse, cyclicFourWeight, ite_eq_right hd]
    simp [gWith]

/-- All cyclic noncentral third layers of order four fit the first five rows
with six bits reserved for other group families. -/
theorem gWith_noncentralCyclicThirdLayerOrderFour_le_finite (n : ℕ) (hn : 47 ≤ n) (hn' : n ≤ 51) :
    gWith HasNoncentralCyclicThirdLayerOrderFour (2 ^ n) ≤ 2 ^ (twoGroupBound n / 4 - 6) := by
  have hcover (G : FiniteGrp.{0}) (hG : Nat.card G = 2 ^ n)
      (h : HasNoncentralCyclicThirdLayerOrderFour G) : ∃ d : Fin (n + 1), CyclicFourProfile n d.val G := by
    obtain ⟨v, w, r, hvw, hv, hr, hchart⟩ := noncentralCyclicThirdLayerOrderFour_chart_cover hG h
    have hv' : v + 1 - 1 = v := by omega
    have hw' : n - (v + 1) - 3 = w := by omega
    have hd : v + 1 < n + 1 := by omega
    refine ⟨⟨v + 1, hd⟩, (show 2 ≤ v + 1 by omega), (show v + 1 + 3 ≤ n by omega),
      ⟨r, (show r < v + 1 by omega)⟩, ?_⟩
    simpa only [hv', hw'] using hchart
  have hu : 20 ≤ twoGroupBound n / 4 := by interval_cases n <;> decide +kernel
  calc
    _ ≤ ∑ d : Fin (n + 1), gWith (CyclicFourProfile n d.val) (2 ^ n) :=
      gWith_le_sum_of_order_cover _ hcover
    _ ≤ ∑ d : Fin (n + 1), 2 ^ (twoGroupBound n / 4 - 20) * cyclicFourWeight n d.val :=
      Finset.sum_le_sum fun d _ => gWith_cyclicFourProfile_le n d.val
    _ ≤ 2 ^ (twoGroupBound n / 4 - 20) * 2 ^ 14 := by
      rw [← Finset.mul_sum]
      exact Nat.mul_le_mul_left _ (sum_cyclicFourWeight_le n hn hn')
    _ = _ := by rw [← pow_add]; congr 1; omega

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_noncentralCyclicThirdLayerOrderFour_le_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_noncentralCyclicThirdLayerOrderFour_le_finite
