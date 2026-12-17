module

public import Erdos1160.HigmanCentralThirdLayerSixteenSupportedIntrinsic
public import Erdos1160.HigmanSixteenRankTwoSupportedFinite

import Erdos1160.HigmanThirdLayerRankOneUnion
import all Erdos1160.TwoGroupSmallThirdLayer

/-!
# Finite bounds for the supported scalar-rank-two family
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace Erdos1160.Higman

open CyclicChartAttachment

/-- The supported scalar-rank-two family fits the finite table with 188 bits
in reserve. The two-column charts use the same indices as the tail charts. -/
theorem gWith_centralThirdLayerSixteenRankTwoSupported_le_finite {n : ℕ}
    (hlo : 47 ≤ n) (hhi : n ≤ 255) :
    gWith HasCentralThirdLayerSixteenRankTwoSupported (2 ^ n) ≤
      2 ^ (twoGroupBound n / 4 - 188) := by
  classical
  let B := twoGroupBound n / 4
  let L := Nat.clog 2 (n + 1)
  let E := B - (2 * L + 188)
  have hB : 2 * L + 188 ≤ B := by
    have h := sixteenRankTwoSupportedTwoColumnsExponent_le_finite (d := n - 6)
      hlo hhi (by omega)
    dsimp only [B, L]
    omega
  let I := {p : Fin (n + 1) × Fin (n + 1) // 2 ≤ p.1.val ∧ p.1.val + 6 ≤ n}
  let Q (i : I) (G : FiniteGrp.{0}) :=
    let d := i.val.1.val
    let k := n - d - 4
    if hk : 3 ≤ k then HasSixteenSupportedTailChart d hk i.val.2.val G
    else ∃ hk : 2 ≤ k, HasDiagonalFirstScalarChart d 3 hk G
  have hcover := gWith_le_sum_of_order_cover Q (n := 2 ^ n)
      (P := HasCentralThirdLayerSixteenRankTwoSupported) (fun G hG hP => by
    let d := Group.rank G
    let k := n - d - 4
    let e : SixteenCentralCoordinates G := hP.2.choose
    have hK : Nat.card (ThirdLayer G) = 2 ^ 4 := by
      rw [Nat.card_congr e.toEquiv]
      change Nat.card (Fin 4 → ZMod 2) = 2 ^ 4
      rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod]
    have hdn : d + 4 ≤ n := rank_add_thirdLayerExponent_le hG hK
    have horder : (4 + k) + d = n := by dsimp [k]; omega
    have hG' : Nat.card G = 2 ^ ((4 + k) + d) :=
      hG.trans (congrArg (2 ^ ·) horder.symm)
    obtain ⟨hk₂, hd, hC⟩ := sixteenRankTwoSupported_diagonal_chart_cover hG' rfl hP
    have hdfin : d < n + 1 := by omega
    have hsum : d + 6 ≤ n := by omega
    by_cases hk₃ : 3 ≤ k
    · obtain ⟨t, _, ht, hT⟩ := sixteenRankTwoSupported_tail_chart_cover hG' rfl hk₃ hP
      have htfin : t < n + 1 := by omega
      let i : I := ⟨(⟨d, hdfin⟩, ⟨t, htfin⟩), hd, hsum⟩
      refine ⟨i, ?_⟩
      change (if hk : 3 ≤ k then HasSixteenSupportedTailChart d hk t G
        else ∃ hk : 2 ≤ k, HasDiagonalFirstScalarChart d 3 hk G)
      rwa [dite_eq_left hk₃]
    · let i : I := ⟨(⟨d, hdfin⟩, 0), hd, hsum⟩
      refine ⟨i, ?_⟩
      change (if hk : 3 ≤ k then HasSixteenSupportedTailChart d hk 0 G
        else ∃ hk : 2 ≤ k, HasDiagonalFirstScalarChart d 3 hk G)
      rw [dite_eq_right hk₃]
      exact ⟨hk₂, hC⟩)
  have hcount (i : I) : gWith (Q i) (2 ^ n) ≤ 2 ^ E := by
    let d := i.val.1.val
    let k := n - d - 4
    have hd : 2 ≤ d := i.property.1
    have hsum : d + 6 ≤ n := i.property.2
    have hk₂ : 2 ≤ k := by dsimp [k]; omega
    have hdk : d + k + 4 = n := by dsimp [k]; omega
    have horder : (4 + k) + d = n := by omega
    rw [← horder]
    by_cases hk₃ : 3 ≤ k
    · have hclass := gWith_le_of_order_cover (P := Q i)
        (Q := HasSixteenSupportedTailChart d hk₃ i.val.2.val)
        (n := 2 ^ ((4 + k) + d)) (fun G _ h => by
          change (if hk : 3 ≤ k then HasSixteenSupportedTailChart d hk i.val.2.val G
            else ∃ hk : 2 ≤ k, HasDiagonalFirstScalarChart d 3 hk G) at h
          rwa [dite_eq_left hk₃] at h)
      have hE := sixteenRankTwoSupportedTailExponent_le_finite hlo hhi hd hk₃ hdk
      apply hclass.trans ((gWith_sixteenSupportedTailChart_le hd hk₃ i.val.2.val).trans ?_)
      apply Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
      dsimp only [E, B, L]
      omega
    · have hk : k = 2 := by omega
      have hclass := gWith_le_of_order_cover (P := Q i)
        (Q := HasDiagonalFirstScalarChart d 3 hk₂) (n := 2 ^ ((4 + k) + d))
        (fun G _ h => by
          change (if hh : 3 ≤ k then HasSixteenSupportedTailChart d hh i.val.2.val G
            else ∃ hh : 2 ≤ k, HasDiagonalFirstScalarChart d 3 hh G) at h
          rw [dite_eq_right hk₃] at h
          obtain ⟨_, h⟩ := h
          exact h)
      have hE := sixteenRankTwoSupportedTwoColumnsExponent_le_finite hlo hhi
        (show d + 2 + 4 = n by omega)
      apply hclass.trans ((gWith_diagonalFirstScalarChart_le (t := 3) hd hk₂).trans ?_)
      apply Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
      change (k + 4) * (d * (d + 1) / 2) + 3 * d * k + 4 * k -
        (d.choose 3 - (d - 2).choose 3) ≤ E
      rw [hk, show 3 * d * 2 = 6 * d by omega]
      dsimp only [E, B, L]
      omega
  have hI : Fintype.card I ≤ (n + 1) * (n + 1) := by
    have h := Fintype.card_le_of_injective
      (Subtype.val : I → Fin (n + 1) × Fin (n + 1)) Subtype.val_injective
    simpa only [Fintype.card_prod, Fintype.card_fin] using h
  have hlog : n + 1 ≤ 2 ^ L := Nat.le_pow_clog (by decide) _
  have hsize : Fintype.card I ≤ 2 ^ (2 * L) := by
    exact hI.trans ((Nat.mul_le_mul hlog hlog).trans_eq (by rw [← pow_add, Nat.two_mul]))
  calc
    _ ≤ ∑ i, gWith (Q i) (2 ^ n) := hcover
    _ ≤ ∑ _i : I, (2 : ℕ) ^ E := Finset.sum_le_sum fun i _ => hcount i
    _ = Fintype.card I * 2 ^ E := by simp
    _ ≤ 2 ^ (2 * L) * 2 ^ E := Nat.mul_le_mul_right _ hsize
    _ = 2 ^ (2 * L + E) := (pow_add _ _ _).symm
    _ = 2 ^ (B - 188) := congrArg (fun e : ℕ => (2 : ℕ) ^ e) (by dsimp only [E]; omega)

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_centralThirdLayerSixteenRankTwoSupported_le_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_centralThirdLayerSixteenRankTwoSupported_le_finite
