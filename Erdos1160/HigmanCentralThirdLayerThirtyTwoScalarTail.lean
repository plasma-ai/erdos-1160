module

public import Erdos1160.HigmanCentralElementaryThirdLayerScalarRankCover
public import Erdos1160.HigmanCentralThirdLayerThirtyTwoRankSevenTail
public import Erdos1160.HigmanThirtyTwoCappedScalarEffective

import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Effective counts for all order-32 scalar ranks at least two
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- The elementary third layer of order 32 has one effective allocation
for all profiles with maximum scalar rank two through six. -/
theorem gWith_thirtyTwoCappedScalarRanksTwoThroughSix_le_effective (n : ℕ) (hn : 256 ≤ n) :
    (gWith (fun G => ∃ r, 2 ≤ r ∧ r ≤ 6 ∧ HasCentralElementaryThirdLayerMaximumScalarRank 4 r G)
      (2 ^ n) : ℝ) ≤ (2 : ℝ) ^ (higmanExponent (n + 1) - (n : ℝ) - 10) := by
  let A := higmanExponent (n + 1) - (n : ℝ) - (2 * (n : ℝ) + 10)
  let E := ⌊A⌋₊
  have hA : 0 ≤ A := by
    have h := thirtyTwoRankCappedExponent_le_effective (n := n) (d := 2) (k := n - 7) (r := 2)
      hn (by decide) (by decide) (by decide) (by omega) (by omega)
    exact (by positivity :
      (0 : ℝ) ≤ centralElementaryThirdLayerRankCappedExponent 4 2 2 (n - 7)).trans h
  have hcount := gWith_centralElementaryThirdLayerMaximumScalarRank_le_of_profile_bound
    (t := 4) (q := 2) (b := 6) n E
    (fun d k r hdk hr hb hd hk => Nat.le_floor (thirtyTwoRankCappedExponent_le_effective hn hr hb hd hk hdk))
  have hcard : (n + 1) ^ 2 ≤ 2 ^ (2 * n) := by
    rw [Nat.mul_comm 2 n, pow_mul]
    exact Nat.pow_le_pow_left (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := n))) _
  have hnat : gWith (fun G => ∃ r, 2 ≤ r ∧ r ≤ 6 ∧ HasCentralElementaryThirdLayerMaximumScalarRank 4 r G)
      (2 ^ n) ≤ 2 ^ (2 * n + E) := by
    rw [pow_add]
    exact hcount.trans (Nat.mul_le_mul_right _ hcard)
  calc
    _ ≤ (↑(2 ^ (2 * n + E) : ℕ) : ℝ) := by exact_mod_cast hnat
    _ = (2 : ℝ) ^ ((2 * n + E : ℕ) : ℝ) := by
      simp only [Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
      push_cast
      have hfloor : (E : ℝ) ≤ A := Nat.floor_le hA
      dsimp [A] at hfloor
      linarith)

/-- The capped and high-rank charts together contribute at most one part
in 512 for the elementary order-32 family with scalar rank at least two. -/
theorem gWith_thirtyTwoScalarRankAtLeastTwo_le_effective (n : ℕ) (hn : 256 ≤ n) :
    (gWith (HasCentralElementaryThirdLayerScalarAtLeast 4 2) (2 ^ n) : ℝ) ≤
      (2 : ℝ) ^ (higmanExponent (n + 1) - (n : ℝ) - 9) := by
  let Q (b : Bool) : FiniteGrp.{0} → Prop := if b then
    fun G => ∃ r, 2 ≤ r ∧ r ≤ 6 ∧ HasCentralElementaryThirdLayerMaximumScalarRank 4 r G
    else HasCentralElementaryThirdLayerScalarAtLeast 4 7
  have hsum := gWith_le_sum_of_order_cover Q (n := 2 ^ n)
    (P := HasCentralElementaryThirdLayerScalarAtLeast 4 2) (fun G _ h => by
      rcases centralElementaryThirdLayer_scalarAtLeast_cover (b := 6) h with h | h
      · exact ⟨true, h⟩
      · exact ⟨false, h⟩)
  rw [Fintype.sum_bool] at hsum
  let A := higmanExponent (n + 1) - (n : ℝ)
  calc
    _ ≤ (gWith (fun G => ∃ r, 2 ≤ r ∧ r ≤ 6 ∧ HasCentralElementaryThirdLayerMaximumScalarRank 4 r G)
        (2 ^ n) : ℝ) + gWith (HasCentralElementaryThirdLayerScalarAtLeast 4 7) (2 ^ n) := by
      exact_mod_cast hsum
    _ ≤ (2 : ℝ) ^ (A - 10) + 2 ^ (A - 10) := add_le_add
      (gWith_thirtyTwoCappedScalarRanksTwoThroughSix_le_effective n hn)
      (gWith_thirtyTwoRankSevenThirdLayer_le_effective n (by omega))
    _ = (2 : ℝ) ^ (A - 9) := by
      rw [show A - 9 = (A - 10) + 1 by ring, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
      ring

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_thirtyTwoScalarRankAtLeastTwo_le_effective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_thirtyTwoScalarRankAtLeastTwo_le_effective
