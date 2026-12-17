module

public import Erdos1160.HigmanCentralThirdLayerSixteenSupportedIntrinsic
public import Erdos1160.HigmanThirtyTwoRankTwoSupportedFinite

import all Erdos1160.TwoGroupSmallThirdLayer
import Erdos1160.HigmanThirdLayerRankOneUnion

/-!
# Finite bounds for the supported order-32 scalar-rank-two family
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace Erdos1160.Higman

open CyclicChartAttachment

/-- The supported scalar-rank-two family fits the finite table with 106 bits
in reserve. The two-column charts use the same indices as the tail charts. -/
theorem gWith_centralThirdLayerThirtyTwoRankTwoSupported_le_finite {n : ℕ}
    (hlo : 47 ≤ n) (hhi : n ≤ 255) :
    gWith HasCentralThirdLayerThirtyTwoRankTwoSupported (2 ^ n) ≤
      2 ^ (twoGroupBound n / 4 - 106) := by
  classical
  let B := twoGroupBound n / 4
  let L := Nat.clog 2 (n + 1)
  let E := B - (2 * L + 106)
  have hB : 2 * L + 106 ≤ B := by
    have h := thirtyTwoRankTwoSupportedTwoColumnsExponent_le_finite (d := n - 7)
      hlo hhi (by omega)
    dsimp only [B, L]
    omega
  let I := {p : Fin (n + 1) × Fin (n + 1) // 2 ≤ p.1.val ∧ p.1.val + 7 ≤ n}
  let Q (i : I) (G : FiniteGrp.{0}) :=
    let d := i.val.1.val
    let k := n - d - 5
    if hk : 3 ≤ k then HasSupportedTailChart d 4 hk i.val.2.val G
    else ∃ hk : 2 ≤ k, HasDiagonalFirstScalarChart d 4 hk G
  have hcover := gWith_le_sum_of_order_cover Q (n := 2 ^ n)
      (P := HasCentralThirdLayerThirtyTwoRankTwoSupported) (fun G hG hP => by
    let d := Group.rank G
    let k := n - d - 5
    let e : CentralElementaryThirdLayerCoordinates 4 G := hP.2.choose
    have hK : Nat.card (ThirdLayer G) = 2 ^ 5 := by
      rw [Nat.card_congr e.toEquiv]
      change Nat.card (Fin 5 → ZMod 2) = 2 ^ 5
      rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod]
    have hdn : d + 5 ≤ n := rank_add_thirdLayerExponent_le hG hK
    have horder : (5 + k) + d = n := by dsimp [k]; omega
    have hG' : Nat.card G = 2 ^ ((5 + k) + d) :=
      hG.trans (congrArg (2 ^ ·) horder.symm)
    obtain ⟨hk₂, hd, hC⟩ := rankTwoSupported_diagonal_chart_cover (t := 4) hG' rfl hP
    have hdfin : d < n + 1 := by omega
    have hsum : d + 7 ≤ n := by omega
    by_cases hk₃ : 3 ≤ k
    · obtain ⟨t, _, ht, hT⟩ := rankTwoSupported_tail_chart_cover (t := 4) hG' rfl hk₃ hP
      have htfin : t < n + 1 := by omega
      let i : I := ⟨(⟨d, hdfin⟩, ⟨t, htfin⟩), hd, hsum⟩
      refine ⟨i, ?_⟩
      change (if hk : 3 ≤ k then HasSupportedTailChart d 4 hk t G
        else ∃ hk : 2 ≤ k, HasDiagonalFirstScalarChart d 4 hk G)
      rwa [dite_eq_left hk₃]
    · let i : I := ⟨(⟨d, hdfin⟩, 0), hd, hsum⟩
      refine ⟨i, ?_⟩
      change (if hk : 3 ≤ k then HasSupportedTailChart d 4 hk 0 G
        else ∃ hk : 2 ≤ k, HasDiagonalFirstScalarChart d 4 hk G)
      rw [dite_eq_right hk₃]
      exact ⟨hk₂, hC⟩)
  have hcount (i : I) : gWith (Q i) (2 ^ n) ≤ 2 ^ E := by
    let d := i.val.1.val
    let k := n - d - 5
    have hd : 2 ≤ d := i.property.1
    have hsum : d + 7 ≤ n := i.property.2
    have hk₂ : 2 ≤ k := by dsimp [k]; omega
    have hdk : d + k + 5 = n := by dsimp [k]; omega
    have horder : (5 + k) + d = n := by omega
    rw [← horder]
    by_cases hk₃ : 3 ≤ k
    · have hclass := gWith_le_of_order_cover (P := Q i)
        (Q := HasSupportedTailChart d 4 hk₃ i.val.2.val)
        (n := 2 ^ ((5 + k) + d)) (fun G _ h => by
          change (if hk : 3 ≤ k then HasSupportedTailChart d 4 hk i.val.2.val G
            else ∃ hk : 2 ≤ k, HasDiagonalFirstScalarChart d 4 hk G) at h
          rwa [dite_eq_left hk₃] at h)
      have hE := thirtyTwoRankTwoSupportedTailExponent_le_finite hlo hhi hd hk₃ hdk
      apply hclass.trans ((gWith_supportedTailChart_le 4 hd hk₃ i.val.2.val).trans ?_)
      apply Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
      change (k + 5) * (d * (d + 1) / 2) + 5 * k + 8 * min 10 d -
        (d.choose 3 - (d - 2).choose 3) - (d - min 10 d).choose 2 ≤ E
      dsimp only [E, B, L]
      omega
    · have hk : k = 2 := by omega
      have hclass := gWith_le_of_order_cover (P := Q i)
        (Q := HasDiagonalFirstScalarChart d 4 hk₂) (n := 2 ^ ((5 + k) + d))
        (fun G _ h => by
          change (if hh : 3 ≤ k then HasSupportedTailChart d 4 hh i.val.2.val G
            else ∃ hh : 2 ≤ k, HasDiagonalFirstScalarChart d 4 hh G) at h
          rw [dite_eq_right hk₃] at h
          obtain ⟨_, h⟩ := h
          exact h)
      have hE := thirtyTwoRankTwoSupportedTwoColumnsExponent_le_finite hlo hhi
        (show d + 2 + 5 = n by omega)
      apply hclass.trans ((gWith_diagonalFirstScalarChart_le (t := 4) hd hk₂).trans ?_)
      apply Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
      change (k + 5) * (d * (d + 1) / 2) + 4 * d * k + 5 * k -
        (d.choose 3 - (d - 2).choose 3) ≤ E
      rw [hk, show 4 * d * 2 = 8 * d by omega]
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
    _ = 2 ^ (B - 106) := congrArg (fun e : ℕ => (2 : ℕ) ^ e) (by dsimp only [E]; omega)

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_centralThirdLayerThirtyTwoRankTwoSupported_le_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_centralThirdLayerThirtyTwoRankTwoSupported_le_finite
