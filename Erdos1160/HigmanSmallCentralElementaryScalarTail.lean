module

public import Erdos1160.HigmanCentralElementaryThirdLayerScalarRankCover
public import Erdos1160.HigmanSmallCentralElementaryScalarArithmetic

import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The effective count with bounded central elementary third-layer dimension
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- The third layer has dimension between five and `n / 128` and some
scalar projection of the mixed pairing has rank at least two. -/
def HasSmallCentralElementaryThirdLayerScalarAtLeastTwo (n : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ t, 5 ≤ t + 1 ∧ 128 * (t + 1) ≤ n ∧ HasCentralElementaryThirdLayerScalarAtLeast t 2 G

/-- The wider window permits dimension up to `n / 48` for scalar rank
at least two. -/
def HasWideCentralElementaryThirdLayerScalarAtLeastTwo (n : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ t, 5 ≤ t + 1 ∧ 48 * (t + 1) ≤ n ∧ HasCentralElementaryThirdLayerScalarAtLeast t 2 G

private theorem gWith_centralElementaryScalarAtLeastTwoWithin_le_effective
    (n c : ℕ) (hn : 640 ≤ n) (hc : 48 ≤ c) :
    (gWith (fun G => ∃ t, 5 ≤ t + 1 ∧ c * (t + 1) ≤ n ∧ HasCentralElementaryThirdLayerScalarAtLeast t 2 G)
      (2 ^ n) : ℝ) ≤ (2 : ℝ) ^ (higmanExponent (n + 1) - (n : ℝ) - 10) := by
  classical
  let A := higmanExponent (n + 1) - (n : ℝ) - (3 * (n : ℝ) + 10)
  let E := ⌊A⌋₊
  let P (G : FiniteGrp.{0}) :=
    ∃ t, 5 ≤ t + 1 ∧ c * (t + 1) ≤ n ∧ HasCentralElementaryThirdLayerScalarAtLeast t 2 G
  let I := {i : Fin (n + 1) // 5 ≤ i.val + 1 ∧ c * (i.val + 1) ≤ n}
  let Q (i : I) (G : FiniteGrp.{0}) :=
    ∃ r, 2 ≤ r ∧ r ≤ n ∧ HasCentralElementaryThirdLayerMaximumScalarRank i.val.val r G
  have hA : 0 ≤ A := by
    have h := wideCentralElementaryRankCappedExponent_le_effective (n := n) (d := 2)
      (k := n - 7) (t := 4) (r := 2) hn (by decide) (by omega) (by decide) (by decide) (by omega) (by omega)
    exact (by positivity :
      (0 : ℝ) ≤ centralElementaryThirdLayerRankCappedExponent 4 2 2 (n - 7)).trans h
  have hcount (i : I) : gWith (Q i) (2 ^ n) ≤ (n + 1) ^ 2 * 2 ^ E :=
    gWith_centralElementaryThirdLayerMaximumScalarRank_le_of_profile_bound
      (t := i.val.val) (q := 2) (b := n) n E
      (fun d k r hdk hr _ hd hk => Nat.le_floor
        (wideCentralElementaryRankCappedExponent_le_effective hn i.property.1
          ((Nat.mul_le_mul_right _ hc).trans i.property.2) hr hd hk hdk))
  have hI : Fintype.card I ≤ n + 1 := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective Subtype.val
      (Subtype.val_injective : Function.Injective (Subtype.val : I → Fin (n + 1)))
  have hsum : gWith P (2 ^ n) ≤
      (n + 1) ^ 3 * 2 ^ E := calc
    _ ≤ ∑ i : I, gWith (Q i) (2 ^ n) := by
      apply gWith_le_sum_of_order_cover Q
      intro G hG h
      obtain ⟨t, ht, htN, hs⟩ := h
      have ht' : t + 1 ≤ n := by
        simpa only [one_mul] using
          (Nat.mul_le_mul_right (t + 1) (show 1 ≤ c by omega)).trans htN
      let i : I := ⟨⟨t, by omega⟩, ht, htN⟩
      rcases centralElementaryThirdLayer_scalarAtLeast_cover (b := n) hs with h | h
      · exact ⟨i, h⟩
      · obtain ⟨d, k, r, hdk, _, hnr, hrd, _, _⟩ :=
          centralElementaryThirdLayer_chart_cover hG (by omega : 0 < n + 1) h
        omega
    _ ≤ ∑ _i : I, (n + 1) ^ 2 * 2 ^ E := Finset.sum_le_sum fun i _ => hcount i
    _ = Fintype.card I * ((n + 1) ^ 2 * 2 ^ E) := by simp
    _ ≤ (n + 1) ^ 3 * 2 ^ E := by
      rw [show (n + 1) ^ 3 = (n + 1) * (n + 1) ^ 2 from pow_succ' _ 2, Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ hI
  have hcard : (n + 1) ^ 3 ≤ 2 ^ (3 * n) := by
    rw [Nat.mul_comm 3 n, pow_mul]
    exact Nat.pow_le_pow_left (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := n))) _
  have hnat : gWith P (2 ^ n) ≤
      2 ^ (3 * n + E) := by
    rw [pow_add]
    exact hsum.trans (Nat.mul_le_mul_right _ hcard)
  calc
    _ ≤ (↑(2 ^ (3 * n + E) : ℕ) : ℝ) := by exact_mod_cast hnat
    _ = (2 : ℝ) ^ ((3 * n + E : ℕ) : ℝ) := by
      simp only [Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
      push_cast
      have hfloor : (E : ℝ) ≤ A := Nat.floor_le hA
      dsimp [A] at hfloor
      linarith)

/-- All allowed third-layer dimensions and scalar ranks share one
effective count allocation. -/
theorem gWith_smallCentralElementaryThirdLayerScalarAtLeastTwo_le_effective (n : ℕ) (hn : 640 ≤ n) :
    (gWith (HasSmallCentralElementaryThirdLayerScalarAtLeastTwo n) (2 ^ n) : ℝ) ≤
      (2 : ℝ) ^ (higmanExponent (n + 1) - (n : ℝ) - 10) :=
  gWith_centralElementaryScalarAtLeastTwoWithin_le_effective n 128 hn (by decide)

/-- Dimensions up to `n / 48` fit the same single allocation. -/
theorem gWith_wideCentralElementaryThirdLayerScalarAtLeastTwo_le_effective (n : ℕ) (hn : 640 ≤ n) :
    (gWith (HasWideCentralElementaryThirdLayerScalarAtLeastTwo n) (2 ^ n) : ℝ) ≤
      (2 : ℝ) ^ (higmanExponent (n + 1) - (n : ℝ) - 10) :=
  gWith_centralElementaryScalarAtLeastTwoWithin_le_effective n 48 hn (by decide)

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_smallCentralElementaryThirdLayerScalarAtLeastTwo_le_effective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_smallCentralElementaryThirdLayerScalarAtLeastTwo_le_effective

/-- info: 'Erdos1160.Higman.gWith_wideCentralElementaryThirdLayerScalarAtLeastTwo_le_effective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_wideCentralElementaryThirdLayerScalarAtLeastTwo_le_effective
