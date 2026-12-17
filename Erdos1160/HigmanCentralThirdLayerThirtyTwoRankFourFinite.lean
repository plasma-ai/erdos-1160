module

public import Erdos1160.HigmanCentralThirdLayerThirtyTwoCappedFinite
public import Erdos1160.HigmanThirtyTwoRankFourFiniteArithmetic

import Erdos1160.HigmanBinaryRankBoundedGaussian
import Erdos1160.HigmanThirdLayerRankOneUnion

/-!
# Finite bounds for the order-32 layer at maximum scalar rank four
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace Erdos1160.Higman

private theorem card_fourRankFourArrays_le {d k : ℕ} (hd : 4 ≤ d) (hk : 4 ≤ k) :
    Nat.card (Fin 4 → {A : Fin d → Fin k → ZMod 2 // HasBinaryArrayRankAtMost 4 A}) ≤
      2 ^ (18 + 16 * (d + k - 4)) := by
  let A := {A : Fin d → Fin k → ZMod 2 // HasBinaryArrayRankAtMost 4 A}
  let E := 4 * (d + k - 4)
  have hA : Nat.card A ≤ 20 * 2 ^ E := card_binaryRankBoundedArray_le_gaussian hd hk
  rw [Nat.card_fun, Nat.card_fin]
  calc
    _ ≤ (20 * 2 ^ E) ^ 4 := Nat.pow_le_pow_left hA 4
    _ = 20 ^ 4 * 2 ^ (E * 4) := by rw [mul_pow, ← pow_mul]
    _ ≤ 2 ^ 18 * 2 ^ (E * 4) := Nat.mul_le_mul_right _ (by decide)
    _ = 2 ^ (18 + 16 * (d + k - 4)) := by
      rw [← pow_add, show E * 4 = 16 * (d + k - 4) by dsimp only [E]; omega]

/-- The actual order-32 groups of maximum scalar rank four fit every finite
row with 30 bits of reserve. -/
theorem gWith_thirtyTwoMaximumScalarRankFour_le_finite {n : ℕ} (hlo : 47 ≤ n) (hhi : n ≤ 255) :
    gWith (HasCentralElementaryThirdLayerMaximumScalarRank 4 4) (2 ^ n) ≤
      2 ^ (twoGroupBound n / 4 - 30) := by
  classical
  let u := twoGroupBound n / 4
  let B := Nat.clog 2 (n + 1)
  let E := u - (B + 30)
  let I := {i : Fin (n + 1) // 4 ≤ i.val ∧ i.val + 9 ≤ n}
  let Q (i : I) := HasCappedFirstScalarChart (k := n - i.val.val - 5) (r := 4) i.val.val 4
    (by have := i.property.2; omega)
  have hB : B + 30 ≤ u := by
    have h := rankFourThirtyTwoExponent_le_finite hlo hhi (d := 4) (k := n - 9)
      (by omega) (by decide) (by omega)
    dsimp only [B, u]
    omega
  have hI : Fintype.card I ≤ 2 ^ B := by
    have h := Fintype.card_le_of_injective (Subtype.val : I → Fin (n + 1)) Subtype.val_injective
    exact (h.trans_eq (Fintype.card_fin _)).trans (Nat.le_pow_clog (by decide) _)
  have hfixed (i : I) : gWith (Q i) (2 ^ n) ≤ 2 ^ E := by
    let d := i.val.val
    let k := n - d - 5
    have hd : 4 ≤ d := i.property.1
    have hk : 4 ≤ k := by have := i.property.2; dsimp only [k, d]; omega
    have hdk : d + k + 5 = n := by have := i.property.2; dsimp only [k, d]; omega
    have horder : (5 + k) + d = n := by omega
    have hchart := gWith_rankCappedFirstScalarChart_le_of_action_bound hd hk (card_fourRankFourArrays_le hd hk)
    rw [show (4 : ℕ) + 1 = 5 by decide, horder] at hchart
    apply hchart.trans (Nat.pow_le_pow_right (by decide) ?_)
    have h := rankFourThirtyTwoExponent_le_finite hlo hhi hdk hd hk
    dsimp only [E, B, u]
    omega
  calc
    _ ≤ ∑ i : I, gWith (Q i) (2 ^ n) := by
      apply gWith_le_sum_of_order_cover Q
      intro G hG h
      obtain ⟨d, k, hdk, _, hd, hk, hchart⟩ := centralElementaryThirdLayer_cappedChart_cover hG h
      let i : I := ⟨⟨d, by omega⟩, hd, by change d + 9 ≤ n; omega⟩
      have he : n - d - 5 = k := by omega
      exact ⟨i, by simpa only [Q, i, he] using hchart⟩
    _ ≤ ∑ _i : I, 2 ^ E := Finset.sum_le_sum fun i _ => hfixed i
    _ = Fintype.card I * 2 ^ E := by simp
    _ ≤ 2 ^ B * 2 ^ E := Nat.mul_le_mul_right _ hI
    _ = 2 ^ (B + E) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by dsimp only [E]; omega)

/-- Combining exact rank four with the existing higher-rank count covers
every actual order-32 group with scalar rank at least four. -/
theorem gWith_thirtyTwoScalarRankAtLeastFour_le_finite {n : ℕ} (hlo : 47 ≤ n) (hhi : n ≤ 255) :
    gWith (HasCentralElementaryThirdLayerScalarAtLeast 4 4) (2 ^ n) ≤
      2 ^ (twoGroupBound n / 4 - 29) := by
  let Q (b : Bool) : FiniteGrp.{0} → Prop := if b then
    HasCentralElementaryThirdLayerMaximumScalarRank 4 4 else HasCentralElementaryThirdLayerScalarAtLeast 4 5
  have hsum := gWith_le_sum_of_order_cover Q (n := 2 ^ n)
    (P := HasCentralElementaryThirdLayerScalarAtLeast 4 4) (fun G _ h => by
      rcases centralElementaryThirdLayer_scalarAtLeast_cover (b := 4) h with h | h
      · obtain ⟨r, hlo, hhi, hr⟩ := h
        have he : r = 4 := by omega
        subst r
        exact ⟨true, hr⟩
      · exact ⟨false, h⟩)
  rw [Fintype.sum_bool] at hsum
  let u := twoGroupBound n / 4
  have hu : 30 ≤ u := by
    have h := rankFourThirtyTwoExponent_le_finite hlo hhi (d := 4) (k := n - 9)
      (by omega) (by decide) (by omega)
    dsimp only [u]
    omega
  have hh : 2 ^ (u - 81) ≤ (2 : ℕ) ^ (u - 30) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ ≤ 2 ^ (u - 30) + 2 ^ (u - 81) := hsum.trans (Nat.add_le_add
      (gWith_thirtyTwoMaximumScalarRankFour_le_finite hlo hhi)
      (gWith_thirtyTwoScalarRankAtLeastFive_le_finite hlo hhi))
    _ ≤ 2 ^ (u - 30) + 2 ^ (u - 30) := Nat.add_le_add_left hh _
    _ = 2 ^ (u - 29) := by rw [show u - 29 = u - 30 + 1 by omega, pow_succ, Nat.mul_two]

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_thirtyTwoMaximumScalarRankFour_le_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_thirtyTwoMaximumScalarRankFour_le_finite

/-- info: 'Erdos1160.Higman.gWith_thirtyTwoScalarRankAtLeastFour_le_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_thirtyTwoScalarRankAtLeastFour_le_finite
