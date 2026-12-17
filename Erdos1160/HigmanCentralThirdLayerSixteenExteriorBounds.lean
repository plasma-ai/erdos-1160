module

public import Erdos1160.HigmanCentralThirdLayerSixteenExteriorIntrinsic
public import Erdos1160.HigmanSixteenRankTwoExteriorArithmetic
public import Erdos1160.HigmanSixteenRankTwoExteriorFinite

import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Finite and effective bounds for the spanning rank-two exterior family
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace Erdos1160.Higman

private abbrev exteriorRawExponent (d k : ℕ) : ℕ :=
  (k + 4) * (d * (d + 1) / 2) + 4 * k + 6 * (d + k) - (d - 2) ^ 2 - (d - 1).choose 2

private theorem three_le_of_exterior_chart {G : FiniteGrp.{0}} {d k : ℕ} {hk : 2 ≤ k}
    (h : HasSixteenRankTwoExteriorChart d hk G) : 3 ≤ k := by
  obtain ⟨C, hC, _⟩ := h
  obtain ⟨_, _, j, hj, _⟩ := hC.2.2.1.2
  exact hj.trans_lt j.isLt

private theorem gWith_sixteenRankTwoExterior_le_of_profile_bound (n E : ℕ) (P : FiniteGrp.{0} → Prop)
    (hcover : ∀ G : FiniteGrp.{0}, Nat.card G = 2 ^ n → P G →
      ∃ d k : ℕ, d + k + 4 = n ∧ 2 ≤ d ∧ ∃ hk : 2 ≤ k, HasSixteenRankTwoExteriorChart d hk G)
    (hE : ∀ d k : ℕ, d + k + 4 = n → 2 ≤ d → 3 ≤ k → exteriorRawExponent d k ≤ E) :
    gWith P (2 ^ n) ≤ (n + 1) * 2 ^ E := by
  classical
  let I := {i : Fin (n + 1) // 2 ≤ i.val ∧ i.val + 7 ≤ n}
  let Q (i : I) := HasSixteenRankTwoExteriorChart (k := n - i.val.val - 4) i.val.val
    (by have := i.property.2; omega)
  have hI : Fintype.card I ≤ n + 1 :=
    (Fintype.card_le_of_injective (Subtype.val : I → Fin (n + 1)) Subtype.val_injective).trans_eq
      (Fintype.card_fin (n + 1))
  have hfixed (i : I) : gWith (Q i) (2 ^ n) ≤ 2 ^ E := by
    let d := i.val.val
    let k := n - d - 4
    have hd : 2 ≤ d := i.property.1
    have hdk : d + k + 4 = n := by have := i.property.2; dsimp [d, k]; omega
    have hk : 3 ≤ k := by have := i.property.2; dsimp [d, k]; omega
    have horder : (4 + k) + d = n := by omega
    have h := gWith_sixteenRankTwoExteriorChart_le hd (show 2 ≤ k by omega)
    rw [horder] at h
    exact h.trans (Nat.pow_le_pow_right (by decide) (hE d k hdk hd hk))
  calc
    _ ≤ ∑ i : I, gWith (Q i) (2 ^ n) := by
      apply gWith_le_sum_of_order_cover Q
      intro G hG h
      obtain ⟨d, k, hdk, hd, hk, hChart⟩ := hcover G hG h
      have hk₃ := three_le_of_exterior_chart hChart
      let i : I := ⟨⟨d, by omega⟩, hd, by change d + 7 ≤ n; omega⟩
      have h' : n - d - 4 = k := by omega
      exact ⟨i, by simpa only [Q, i, h'] using hChart⟩
    _ ≤ ∑ _i : I, 2 ^ E := Finset.sum_le_sum fun i _ => hfixed i
    _ = Fintype.card I * 2 ^ E := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hI

private theorem spanning_exterior_profile_cover {n : ℕ} (G : FiniteGrp.{0})
    (hG : Nat.card G = 2 ^ n) (h : HasCentralThirdLayerSixteenRankTwoSpanning G) :
    ∃ d k : ℕ, d + k + 4 = n ∧ 2 ≤ d ∧ ∃ hk : 2 ≤ k, HasSixteenRankTwoExteriorChart d hk G := by
  obtain ⟨d, k, hdk, _, hd, hk, hChart⟩ := sixteenRankTwoSpanning_exterior_chart_cover hG h
  exact ⟨d, k, hdk, hd, hk, hChart⟩

/-- A group family covered by rank-two exterior charts fits every finite
quarter-bit row with 147 bits of reserve. -/
theorem gWith_sixteenRankTwoExterior_le_finite {n : ℕ} (hlo : 47 ≤ n) (hhi : n ≤ 255)
    (P : FiniteGrp.{0} → Prop)
    (hcover : ∀ G : FiniteGrp.{0}, Nat.card G = 2 ^ n → P G →
      ∃ d k : ℕ, d + k + 4 = n ∧ 2 ≤ d ∧ ∃ hk : 2 ≤ k, HasSixteenRankTwoExteriorChart d hk G) :
    gWith P (2 ^ n) ≤ 2 ^ (twoGroupBound n / 4 - 147) := by
  let B := 2 * Nat.clog 2 (n + 1)
  let E := twoGroupBound n / 4 - (B + 147)
  have hE (d k : ℕ) (hdk : d + k + 4 = n) (hd : 2 ≤ d) (hk : 3 ≤ k) :
      exteriorRawExponent d k ≤ E := by
    have h := sixteenRankTwoExteriorExponent_le_finite hlo hhi hd hk hdk
    change exteriorRawExponent d k + B + 147 ≤ twoGroupBound n / 4 at h
    dsimp only [E]
    omega
  have hB : B + 147 ≤ twoGroupBound n / 4 := by
    have h := sixteenRankTwoExteriorExponent_le_finite hlo hhi (d := 2) (k := n - 6)
      (by decide) (by omega) (by omega)
    change exteriorRawExponent 2 (n - 6) + B + 147 ≤ twoGroupBound n / 4 at h
    omega
  have hcard : n + 1 ≤ 2 ^ B := (Nat.le_pow_clog (by decide) _).trans
    (Nat.pow_le_pow_right (by decide) (by dsimp only [B]; omega))
  calc
    _ ≤ (n + 1) * 2 ^ E := gWith_sixteenRankTwoExterior_le_of_profile_bound n E P hcover hE
    _ ≤ 2 ^ B * 2 ^ E := Nat.mul_le_mul_right _ hcard
    _ = 2 ^ (B + E) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by dsimp only [E]; omega)

/-- The spanning rank-two actual group count fits every finite quarter-bit
row with 147 bits of reserve. -/
theorem gWith_sixteenRankTwoSpanning_le_finite {n : ℕ} (hlo : 47 ≤ n) (hhi : n ≤ 255) :
    gWith HasCentralThirdLayerSixteenRankTwoSpanning (2 ^ n) ≤ 2 ^ (twoGroupBound n / 4 - 147) :=
  gWith_sixteenRankTwoExterior_le_finite hlo hhi _ spanning_exterior_profile_cover

private theorem exteriorRawExponent_le_arithmetic (d k : ℕ) :
    exteriorRawExponent d k ≤ sixteenRankTwoExteriorExponent d k := by
  change (k + 4) * (d * (d + 1) / 2) + 4 * k + 6 * (d + k) - (d - 2) ^ 2 - (d - 1).choose 2 ≤ _
  unfold sixteenRankTwoExteriorExponent
  rw [Nat.add_mul]
  omega

/-- The spanning rank-two actual groups fit the effective tail allowance. -/
theorem gWith_sixteenRankTwoSpanning_le_effective (n : ℕ) (hn : 256 ≤ n) :
    (gWith HasCentralThirdLayerSixteenRankTwoSpanning (2 ^ n) : ℝ) ≤
      (2 : ℝ) ^ (higmanExponent (n + 1) - (n : ℝ) - 12) := by
  let A := higmanExponent (n + 1) - (n : ℝ) - (2 * (n : ℝ) + 12)
  let E := ⌊A⌋₊
  have hraw (d k : ℕ) (hdk : d + k + 4 = n) (hd : 2 ≤ d) (hk : 3 ≤ k) :
      (exteriorRawExponent d k : ℝ) ≤ A := by
    have h := sixteenRankTwoExteriorExponent_le_effective hn hd hk hdk
    have he : (exteriorRawExponent d k : ℝ) ≤ sixteenRankTwoExteriorExponent d k := by
      exact_mod_cast exteriorRawExponent_le_arithmetic d k
    dsimp only [A]
    linarith
  have hA : 0 ≤ A := (by positivity : (0 : ℝ) ≤ exteriorRawExponent 2 (n - 6)).trans
    (hraw 2 (n - 6) (by omega) (by decide) (by omega))
  have hcount := gWith_sixteenRankTwoExterior_le_of_profile_bound n E
    HasCentralThirdLayerSixteenRankTwoSpanning spanning_exterior_profile_cover
    (fun d k hdk hd hk => Nat.le_floor (hraw d k hdk hd hk))
  have hcard : n + 1 ≤ 2 ^ (2 * n) := (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := n))).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hnat : gWith HasCentralThirdLayerSixteenRankTwoSpanning (2 ^ n) ≤ 2 ^ (2 * n + E) := by
    rw [pow_add]
    exact hcount.trans (Nat.mul_le_mul_right _ hcard)
  calc
    _ ≤ (↑(2 ^ (2 * n + E) : ℕ) : ℝ) := by exact_mod_cast hnat
    _ = (2 : ℝ) ^ ((2 * n + E : ℕ) : ℝ) := by
      simp only [Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
      push_cast
      have hfloor : (E : ℝ) ≤ A := Nat.floor_le hA
      dsimp only [A] at hfloor
      linarith)

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_sixteenRankTwoSpanning_le_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_sixteenRankTwoSpanning_le_finite

/-- info: 'Erdos1160.Higman.gWith_sixteenRankTwoSpanning_le_effective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_sixteenRankTwoSpanning_le_effective
