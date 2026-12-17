module

public import Erdos1160.HigmanSimsCoreJacobiBreadth

/-!
# Exhaustion of large binary profiles above rank five thirds of the complement
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

open Higman

private theorem offCritical_gap_of_rank_outside_near_window {m d z : ℕ}
    (hz : 10000000000 ≤ z) (hm : m ≤ 6 * z)
    (hgap : 100 * d < 199 * z ∨ 21 * z < 10 * d) :
    4 * (Real.sqrt (3 * (z : ℝ)) + 1) * z + 64 * m ≤ ((d : ℝ) - 2 * z) ^ 2 := by
  have hzR : (10000000000 : ℝ) ≤ z := by exact_mod_cast hz
  have hz₀ : 0 ≤ (z : ℝ) := by positivity
  have hmR : (m : ℝ) ≤ 6 * z := by exact_mod_cast hm
  have hprod : (10000000000 : ℝ) * z ≤ (z : ℝ) ^ 2 := by
    simpa only [pow_two] using mul_le_mul_of_nonneg_right hzR hz₀
  have hroot : Real.sqrt (3 * (z : ℝ)) ≤ (z : ℝ) / 50000 :=
    (Real.sqrt_le_left (by positivity)).mpr (by nlinarith only [hprod, hz₀])
  have hcost : 4 * (Real.sqrt (3 * (z : ℝ)) + 1) * z + 64 * m ≤ ((z : ℝ) / 100) ^ 2 := by
    have hr := mul_le_mul_of_nonneg_right hroot hz₀
    nlinarith only [hr, hmR, hprod, hz₀]
  apply hcost.trans
  rcases hgap with hlow | hhigh
  · have hs : (100 : ℝ) * d < 199 * z := by exact_mod_cast hlow
    have ht : (z : ℝ) / 100 ≤ -((d : ℝ) - 2 * z) := by linarith only [hs]
    simpa only [neg_sq] using pow_le_pow_left₀ (by positivity : 0 ≤ (z : ℝ) / 100) ht 2
  · have hs : (21 : ℝ) * z < 10 * d := by exact_mod_cast hhigh
    have ht : (z : ℝ) / 100 ≤ (d : ℝ) - 2 * z := by linarith only [hs, hz₀]
    exact pow_le_pow_left₀ (by positivity) ht 2

/-- Above the lower edge of the leading cubic rank region, the prior
off-critical count and the Jacobi exclusion cover every binary profile. -/
theorem FourthHeightMiddleRankRemainder.not_binary_of_high_rank {m d c : ℕ}
    {P : SimsOuterProfile m d c} {G : FiniteGrp.{0}} [Group.IsNilpotent G]
    (h : FourthHeightMiddleRankRemainder m G) (W : P.Witness G) (S : SimsPrescribedFirstSecond G)
    (hcore : P.coreSize = S.flag.length) (hcard : Nat.card G = 2 ^ m) (hc : 3 ≤ c) (hcm : c ≤ m)
    (hd : Group.rank G = d) (hz : 10000000000 ≤ m - d)
    (hrank : 5 * (m - d) ≤ 3 * d) : ¬ (∀ j, P.radixExponent 1 j = 1) := by
  intro h₁
  by_cases hwin : 199 * (m - d) ≤ 100 * d ∧ 10 * d ≤ 21 * (m - d)
  · exact h.not_nearCritical W S hcore hcard hc hcm h₁ (by omega) hwin.1 hwin.2
  have hdₘ : d ≤ m := by omega
  have hmid := h.1.2.1
  rw [hd] at hmid
  have hm : m ≤ 6 * (m - d) := by omega
  have hgap := offCritical_gap_of_rank_outside_near_window hz hm (by omega :
    100 * d < 199 * (m - d) ∨ 21 * (m - d) < 10 * d)
  have h₂ := W.second_radix_one_of_binaryFirst h₁
  rcases simsVariableWedge_or_offCriticalBinary_of_rank W S hcore hdₘ hc hcm h₁ h₂
    (by omega) hrank hgap with hw | ho
  · exact h.2.1 (Or.inr hw)
  · exact h.2.1 (Or.inl ho)

end Erdos1160
