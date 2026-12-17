module

public import Erdos1160.HigmanSimsNonbinaryRemainder
import all Erdos1160.HigmanSimsFirstHeightBudget

/-!
# High-rank profiles with large abelianization excess
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

variable {m d c : ℕ} {P : SimsOuterProfile m d c}

/-- At high rank, the first-pair savings pay for all later mixed entries
when twice the first excess exceeds the core size by at least thirty-two. -/
theorem SimsOuterProfile.Witness.highRank_exponent_of_large_firstExcess
    {G : Type} [Group G] [Finite G] (W : P.Witness G)
    (hm : 100 ≤ m) (hd : d ≤ m) (hc : 3 ≤ c) (hrank : 5 * (m - d) ≤ 3 * d)
    (he : P.coreSize + 32 ≤ 2 * P.firstExcess) :
    (P.totalExponent : ℝ) ≤ (2 / 27 : ℝ) * m ^ 3 - (5 / 2) * m ^ 2 := by
  let z := m - d
  let D := d.choose 2
  let H := P.tailHeight
  let T := P.layout.layerSize 2 * H + P.higherPairs
  let e := P.firstExcess
  let s := P.coreSize
  have hsplit : d + z = m := Nat.add_sub_of_le hd
  have hsum : (d : ℝ) + z = m := by exact_mod_cast hsplit
  have hmR : (100 : ℝ) ≤ m := by exact_mod_cast hm
  have hdR : (d : ℝ) ≤ m := by exact_mod_cast hd
  have hd₀ : (0 : ℝ) ≤ d := by positivity
  have hz₀ : (0 : ℝ) ≤ z := by positivity
  have hhi : 5 * (z : ℝ) ≤ 3 * d := by exact_mod_cast hrank
  have hdz : 5 * (m : ℝ) / 8 ≤ d := by linarith only [hsum, hhi]
  have hzm : (z : ℝ) ≤ 3 * (m : ℝ) / 8 := by linarith only [hsum, hhi]
  have hd₂ : (5 * (m : ℝ) / 8) ^ 2 ≤ (d : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hdz 2
  have hz₂ : (z : ℝ) ^ 2 ≤ (3 * (m : ℝ) / 8) ^ 2 :=
    pow_le_pow_left₀ hz₀ hzm 2
  have hD : (D : ℝ) = d * ((d : ℝ) - 1) / 2 := Nat.cast_choose_two ℝ d
  have hDreserve : 3 * (m : ℝ) ^ 2 ≤ 16 * D := by
    have hlarge := mul_nonneg (show 0 ≤ (m : ℝ) - 64 by linarith only [hmR])
      (by positivity : (0 : ℝ) ≤ m)
    nlinarith only [hD, hd₂, hdR, hlarge]
  have hDz : (z : ℝ) ^ 2 ≤ D := by
    nlinarith only [hz₂, hDreserve, sq_nonneg (m : ℝ)]
  have hcounts := W.totalExponent_add_firstExcess_le hc
  change P.totalExponent + e * D + _ + _ ≤ z * D + d * z + s * T + H ^ 2 at hcounts
  have hraw : P.totalExponent + e * D ≤ z * D + d * z + s * T + H ^ 2 := by omega
  have hrawR := (Nat.cast_le (α := ℝ)).mpr hraw
  push_cast only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] at hrawR
  have hpair := height_pair_bounds (P := P) hc
  have hH : (H : ℝ) ^ 2 ≤ (z : ℝ) ^ 2 := by exact_mod_cast hpair.1
  have hT : 2 * (T : ℝ) ≤ (z : ℝ) ^ 2 := by exact_mod_cast hpair.2.1
  have hcredit : (s : ℝ) + 32 ≤ 2 * e := by exact_mod_cast he
  have hsteps := mul_le_mul_of_nonneg_right hcredit (Nat.cast_nonneg (α := ℝ) D)
  have hcharge := mul_le_mul_of_nonneg_left (hT.trans hDz) (Nat.cast_nonneg (α := ℝ) s)
  have hcost : (s : ℝ) * T + 3 * (m : ℝ) ^ 2 ≤ (e : ℝ) * D := by
    nlinarith only [hsteps, hcharge, hDreserve]
  have hlinear : (d : ℝ) * z + (H : ℝ) ^ 2 ≤ 3 * (m : ℝ) ^ 2 / 8 := by
    have hmz := mul_le_mul_of_nonneg_left hzm (by positivity : (0 : ℝ) ≤ m)
    rw [← hsum] at hmz ⊢
    nlinarith only [hmz, hH]
  have hbase : (z : ℝ) * D ≤ (2 / 27 : ℝ) * m ^ 3 := by
    have hfactor : ((d : ℝ) - 2 * z) ^ 2 * (4 * d + z) =
        4 * (m : ℝ) ^ 3 - 27 * (d : ℝ) ^ 2 * z := by rw [← hsum]; ring
    have hnonneg := mul_nonneg (sq_nonneg ((d : ℝ) - 2 * z))
      (by positivity : 0 ≤ 4 * (d : ℝ) + z)
    have hDz' := congrArg (fun k : ℝ => (z : ℝ) * k) hD
    nlinarith only [hfactor, hnonneg, hDz', mul_nonneg hd₀ hz₀]
  nlinarith only [hrawR, hcost, hlinear, hbase, sq_nonneg (m : ℝ)]

/-- Count the large first-excess profiles within the existing rank-budget sum. -/
theorem hasSimsRankBudgetProfile_of_highRank_large_firstExcess
    {G : FiniteGrp.{0}} (W : P.Witness G) (hm : 100 ≤ m) (hd : d ≤ m)
    (hc : 3 ≤ c) (hcm : c ≤ m) (hrank : 5 * (m - d) ≤ 3 * d)
    (he : P.coreSize + 32 ≤ 2 * P.firstExcess) :
    HasSimsRankBudgetProfile m G :=
  ⟨⟨d, Nat.lt_succ_of_le hd⟩, ⟨⟨c, Nat.lt_succ_of_le hcm⟩, hc⟩, P, W,
    Or.inl (W.highRank_exponent_of_large_firstExcess hm hd hc hrank he)⟩

end Erdos1160.Higman

namespace Erdos1160

open Higman

/-- Every high-rank chart left in the actual rank remainder has small first
excess relative to its core. -/
theorem LowRankMiddleRankRemainder.firstExcess_lt_of_high_rank
    {m d c : ℕ} {P : SimsOuterProfile m d c} {G : FiniteGrp.{0}}
    (h : LowRankMiddleRankRemainder m G) (W : P.Witness G)
    (hm : 100 ≤ m) (hd : d ≤ m) (hc : 3 ≤ c) (hcm : c ≤ m)
    (hrank : 5 * (m - d) ≤ 3 * d) : 2 * P.firstExcess < P.coreSize + 32 :=
  lt_of_not_ge fun he => h.2 (hasSimsRankBudgetProfile_of_highRank_large_firstExcess W hm hd hc hcm hrank he)

end Erdos1160

/-- info: 'Erdos1160.LowRankMiddleRankRemainder.firstExcess_lt_of_high_rank' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.LowRankMiddleRankRemainder.firstExcess_lt_of_high_rank
