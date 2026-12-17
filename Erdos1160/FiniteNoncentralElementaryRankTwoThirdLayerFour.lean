module

public import Erdos1160.HigmanNoncentralThirdLayerFourElementaryRankTwoIntrinsic
public import Erdos1160.TwoGroupTable

import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Tactic.IntervalCases

/-!
# Finite counts with a noncentral elementary third layer of order four and rank two
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace Erdos1160.Higman

private def elementaryRankTwoFourExponent (n d : ℕ) : ℕ :=
  let v := d - 1
  let w := n - d - 4
  (w + 2 + 2) * ((v + 1) * (v + 1 + 1) / 2) + 3 * (w + 2) + 2 * v -
    2 * (v * (v + 1) / 2)

private def elementaryRankTwoFourWeight (n d : ℕ) : ℕ :=
  if 2 ≤ d ∧ d + 4 ≤ n then
    d * 2 ^ (elementaryRankTwoFourExponent n d - (twoGroupBound n / 4 - 50))
  else 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem sum_elementaryRankTwoFourWeight_le (n : ℕ) (hn : 47 ≤ n) (hn' : n ≤ 51) :
    (∑ d : Fin (n + 1), elementaryRankTwoFourWeight n d.val) ≤ 2 ^ 14 := by
  interval_cases n <;> decide +kernel

private def ElementaryRankTwoFourProfile (n d : ℕ) (G : FiniteGrp.{0}) : Prop :=
  2 ≤ d ∧ d + 4 ≤ n ∧
    ∃ r : Fin d, ∃ hr : r.val ≤ n - d - 4,
      HasProjectedElementaryRankTwoNoncentralFourChart (d := d - 1) hr G

private theorem gWith_elementaryRankTwoFourProfile_le (n d : ℕ) :
    gWith (ElementaryRankTwoFourProfile n d) (2 ^ n) ≤
      2 ^ (twoGroupBound n / 4 - 50) * elementaryRankTwoFourWeight n d := by
  by_cases hd : 2 ≤ d ∧ d + 4 ≤ n
  · let Q (r : Fin d) (G : FiniteGrp.{0}) :=
      ∃ hr : r.val ≤ n - d - 4, HasProjectedElementaryRankTwoNoncentralFourChart (d := d - 1) hr G
    have hn : (2 + (n - d - 4 + 2)) + (d - 1 + 1) = n := by omega
    have hr (r : Fin d) : gWith (Q r) (2 ^ n) ≤ 2 ^ elementaryRankTwoFourExponent n d := by
      by_cases hk : r.val ≤ n - d - 4
      · rw [← congrArg (fun a : ℕ => 2 ^ a) hn]
        exact (gWith_le_of_order_cover (Q := HasProjectedElementaryRankTwoNoncentralFourChart (d := d - 1) hk)
          (fun _ _ h => by obtain ⟨_, h⟩ := h; exact h)).trans
            (gWith_projectedElementaryRankTwoNoncentralFourChart_le (d := d - 1) hk)
      · have hfalse : Q r = fun _ => False := by
          funext G
          exact propext (iff_false_intro fun h => hk h.choose)
        rw [hfalse]
        simp [gWith]
    have he : elementaryRankTwoFourExponent n d ≤
        (twoGroupBound n / 4 - 50) + (elementaryRankTwoFourExponent n d - (twoGroupBound n / 4 - 50)) := by omega
    calc
      _ ≤ ∑ r, gWith (Q r) (2 ^ n) :=
        gWith_le_sum_of_order_cover Q (P := ElementaryRankTwoFourProfile n d) (fun _ _ h => h.2.2)
      _ ≤ ∑ _r : Fin d, 2 ^ elementaryRankTwoFourExponent n d := Finset.sum_le_sum fun r _ => hr r
      _ = d * 2 ^ elementaryRankTwoFourExponent n d := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rfl
      _ ≤ 2 ^ (twoGroupBound n / 4 - 50) * elementaryRankTwoFourWeight n d := by
        rw [elementaryRankTwoFourWeight, ite_eq_left hd, mul_left_comm, ← pow_add]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) he)
  · have hfalse : ElementaryRankTwoFourProfile n d = fun _ => False := by
      funext G
      exact propext (iff_false_intro fun h => hd ⟨h.1, h.2.1⟩)
    rw [hfalse, elementaryRankTwoFourWeight, ite_eq_right hd]
    simp [gWith]

/-- The elementary rank-two groups fit the first five rows with 36 bits reserved. -/
theorem gWith_noncentralElementaryThirdLayerOrderFourRankTwo_le_finite (n : ℕ) (hn : 47 ≤ n) (hn' : n ≤ 51) :
    gWith HasNoncentralElementaryThirdLayerOrderFourRankTwo (2 ^ n) ≤ 2 ^ (twoGroupBound n / 4 - 36) := by
  have hcover (G : FiniteGrp.{0}) (hG : Nat.card G = 2 ^ n)
      (h : HasNoncentralElementaryThirdLayerOrderFourRankTwo G) : ∃ d : Fin (n + 1), ElementaryRankTwoFourProfile n d.val G := by
    obtain ⟨v, w, hvw, hv, r, hr, hrw, hchart⟩ :=
      noncentralElementaryThirdLayerOrderFourRankTwo_projected_chart_cover G hG h
    have hv' : v + 1 - 1 = v := by omega
    have hw' : n - (v + 1) - 4 = w := by omega
    have hd : v + 1 < n + 1 := by omega
    refine ⟨⟨v + 1, hd⟩, (show 2 ≤ v + 1 by omega), (show v + 1 + 4 ≤ n by omega),
      ⟨r, (show r < v + 1 by omega)⟩, (show r ≤ n - (v + 1) - 4 by omega), ?_⟩
    simpa only [hv', hw'] using hchart
  have hu : 50 ≤ twoGroupBound n / 4 := by interval_cases n <;> decide +kernel
  calc
    _ ≤ ∑ d : Fin (n + 1), gWith (ElementaryRankTwoFourProfile n d.val) (2 ^ n) :=
      gWith_le_sum_of_order_cover _ hcover
    _ ≤ ∑ d : Fin (n + 1), 2 ^ (twoGroupBound n / 4 - 50) * elementaryRankTwoFourWeight n d.val :=
      Finset.sum_le_sum fun d _ => gWith_elementaryRankTwoFourProfile_le n d.val
    _ ≤ 2 ^ (twoGroupBound n / 4 - 50) * 2 ^ 14 := by
      rw [← Finset.mul_sum]
      exact Nat.mul_le_mul_left _ (sum_elementaryRankTwoFourWeight_le n hn hn')
    _ = _ := by rw [← pow_add]; congr 1; omega

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_noncentralElementaryThirdLayerOrderFourRankTwo_le_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_noncentralElementaryThirdLayerOrderFourRankTwo_le_finite
