module

public import Erdos1160.HigmanCentralThirdLayerThirtyTwoRankTwoExteriorChart
public import Erdos1160.HigmanThirtyTwoRankTwoExteriorFiniteArithmetic

import Erdos1160.HigmanBinaryRankBoundedGaussian
import Erdos1160.HigmanJacobiExteriorColumn
import Erdos1160.HigmanThirdLayerRankOneUnion

/-! # Count the order-32 exterior charts of maximum scalar rank two -/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace Erdos1160.Higman

private theorem card_thirtyTwoRankTwoExteriorActions_le {d k : ℕ} (hd : 2 ≤ d) (hk : 2 ≤ k) :
    Nat.card {A : Fin 4 → Fin d → Fin k → ZMod 2 // HasThirtyTwoRankTwoExteriorActions A} ≤
      2 ^ (16 + 8 * (d + k - 2)) := by
  let X := {A : Fin 4 → Fin d → Fin k → ZMod 2 // HasThirtyTwoRankTwoExteriorActions A}
  let T := {A : Fin d → Fin k → ZMod 2 // HasBinaryArrayRankAtMost 2 A}
  let encode (A : X) : Fin 4 → T := fun l => ⟨A.val l, A.property.1 l⟩
  have hinj : Function.Injective encode := by
    intro A B h
    apply Subtype.ext
    funext l
    exact congrArg (fun q : Fin 4 → T => (q l).val) h
  have hT : Nat.card T ≤ 16 * 2 ^ (2 * (d + k - 2)) :=
    (card_binaryRankBoundedArray_le_gaussian hd hk).trans (Nat.mul_le_mul_right _ (by decide))
  calc
    _ ≤ Nat.card (Fin 4 → T) := Nat.card_le_card_of_injective encode hinj
    _ = Nat.card T ^ 4 := by rw [Nat.card_fun, Nat.card_fin]
    _ ≤ (16 * 2 ^ (2 * (d + k - 2))) ^ 4 := Nat.pow_le_pow_left hT 4
    _ = _ := by
      rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_add, ← pow_mul]
      congr 1
      omega

private theorem gWith_thirtyTwoRankTwoExteriorChart_le {d k : ℕ} (hd : 2 ≤ d) (hk : 2 ≤ k) :
    gWith (HasJointScalarChart d hk HasThirtyTwoRankTwoExteriorActions) (2 ^ ((5 + k) + d)) ≤
      2 ^ ((k + 5) * (d * (d + 1) / 2) + 5 * k + (16 + 8 * (d + k - 2)) -
        (d.choose 3 - (d - 2).choose 3) - (d - 1).choose 2) := by
  apply gWith_jointScalarChart_le hd hk _ (card_thirtyTwoRankTwoExteriorActions_le hd hk)
  intro A hA
  obtain ⟨l, i, j, hj, h⟩ := hA.2
  exact ⟨l, choose_sub_one_two_le_finrank_range_restrictedJacobi_of_exterior hk
    (scalarArrayPairing (A l)) i j hj (by simpa only [scalarArrayPairing_apply_single] using h)⟩

/-- The exterior branch uses at most one part in `2^64` of each finite row allowance. -/
theorem gWith_centralThirdLayerThirtyTwoRankTwoExterior_le_finite {n : ℕ}
    (hlo : 47 ≤ n) (hhi : n ≤ 255) :
    gWith HasCentralThirdLayerThirtyTwoRankTwoExterior (2 ^ n) ≤ 2 ^ (twoGroupBound n / 4 - 64) := by
  classical
  let u := twoGroupBound n / 4
  let B := Nat.clog 2 (n + 1)
  let E := u - (B + 64)
  let I := {i : Fin (n + 1) // 2 ≤ i.val ∧ i.val + 8 ≤ n}
  let Q (i : I) (G : FiniteGrp.{0}) :=
    let d := i.val.val
    let k := n - d - 5
    have hk : 2 ≤ k := by have := i.property.2; dsimp only [d, k]; omega
    HasJointScalarChart d hk HasThirtyTwoRankTwoExteriorActions G
  have hB : B + 64 ≤ u := by
    have h := thirtyTwoRankTwoExteriorExponent_le_finite hlo hhi (d := 2) (k := n - 7)
      (by omega) (by decide) (by omega)
    dsimp only [B, u]
    omega
  have hI : Fintype.card I ≤ 2 ^ B := by
    have h := Fintype.card_le_of_injective (Subtype.val : I → Fin (n + 1)) Subtype.val_injective
    exact (h.trans_eq (Fintype.card_fin _)).trans (Nat.le_pow_clog (by decide) _)
  have hfixed (i : I) : gWith (Q i) (2 ^ n) ≤ 2 ^ E := by
    let d := i.val.val
    let k := n - d - 5
    have hd : 2 ≤ d := i.property.1
    have hk : 3 ≤ k := by have := i.property.2; dsimp only [k, d]; omega
    have hdk : d + k + 5 = n := by have := i.property.2; dsimp only [k, d]; omega
    have horder : (5 + k) + d = n := by omega
    have h := gWith_thirtyTwoRankTwoExteriorChart_le hd (show 2 ≤ k by omega)
    rw [horder] at h
    apply h.trans (Nat.pow_le_pow_right (by decide) ?_)
    have ha := thirtyTwoRankTwoExteriorExponent_le_finite hlo hhi hdk hd hk
    dsimp only [E, B, u]
    omega
  calc
    _ ≤ ∑ i : I, gWith (Q i) (2 ^ n) := by
      apply gWith_le_sum_of_order_cover Q
      intro G hG h
      obtain ⟨d, k, hdk, hd, hk, c, hrel, hchart⟩ := thirtyTwoMaximumScalarRankTwo_exterior_chart_cover hG h
      obtain ⟨l, i, j, hj, he⟩ := hrel.2.1.2
      have hk' : 3 ≤ k := hj.trans_lt j.isLt
      let a : I := ⟨⟨d, by omega⟩, hd, by change d + 8 ≤ n; omega⟩
      have he' : k = n - d - 5 := by omega
      subst k
      exact ⟨a, c, hrel, hchart⟩
    _ ≤ ∑ _i : I, 2 ^ E := Finset.sum_le_sum fun i _ => hfixed i
    _ = Fintype.card I * 2 ^ E := by simp
    _ ≤ 2 ^ B * 2 ^ E := Nat.mul_le_mul_right _ hI
    _ = 2 ^ (u - 64) := by rw [← pow_add, show B + E = u - 64 by dsimp only [E]; omega]

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_centralThirdLayerThirtyTwoRankTwoExterior_le_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_centralThirdLayerThirtyTwoRankTwoExterior_le_finite
