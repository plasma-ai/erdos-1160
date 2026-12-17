module

public import Erdos1160.HigmanCentralThirdLayerFourRankTwoIntrinsic
public import Erdos1160.HigmanThirdLayerRankOneUnion
public import Erdos1160.TwoGroupTable

/-!
# Finite rank-two order-four row comparison
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

private def rankTwoFourBranchExponents (d k : ℕ) : ℕ × ℕ × ℕ :=
  let D := d * (d + 1) / 2
  let S₀ := d.choose 3 - (d - 2).choose 3
  (k * D - S₀ - (d - 1).choose 2 + 2 * D + 2 * k + 2 * (d + k),
    k * D - S₀ - 2 * (d - 3) + 2 * D + 2 * k + d * 2,
    k * D - S₀ + 2 * D + 2 * k + 4)

private theorem rankTwoFourRowCertificate :
    ∀ n : Fin 52, 47 ≤ n.val →
      23 ≤ twoGroupBound n.val / 4 ∧
      ∀ d : Fin 52, 2 ≤ d.val → d.val + 4 ≤ n.val →
        let E := rankTwoFourBranchExponents d.val (n.val - d.val - 2)
        let B := twoGroupBound n.val / 4 - 23
        E.1 ≤ B ∧ E.2.1 ≤ B ∧ E.2.2 ≤ B := by
  decide +kernel

/-- The three rank-two pencil cases fit the first five finite rows with fifteen bits in reserve
once counted at each fixed profile. -/
theorem central_thirdLayer_four_rankTwo_classes_le_row_budget_of_profile (n : ℕ)
    (hn : 47 ≤ n) (hn' : n ≤ 51)
    (hprofile : ∀ {d k : ℕ}, 2 ≤ d → 2 ≤ k →
      let D := d * (d + 1) / 2
      let S₀ := d.choose 3 - (d - 2).choose 3
      gWith (fun G => Group.rank G = d ∧ HasCentralThirdLayerFourRankTwo G) (2 ^ ((2 + k) + d)) ≤
        2 ^ (k * D - S₀ - (d - 1).choose 2 + 2 * D + 2 * k + 2 * (d + k)) +
        2 ^ (k * D - S₀ - 2 * (d - 3) + 2 * D + 2 * k + d * 2) +
        2 ^ (k * D - S₀ + 2 * D + 2 * k + 4)) :
    gWith HasCentralThirdLayerFourRankTwo (2 ^ n) ≤ 2 ^ (twoGroupBound n / 4 - 15) := by
  classical
  let I := {d : Fin (n + 1) // 2 ≤ d.val ∧ d.val + 4 ≤ n}
  let Q (i : I) (G : FiniteGrp.{0}) : Prop :=
    Group.rank G = i.val.val ∧ HasCentralThirdLayerFourRankTwo G
  have hcover : gWith HasCentralThirdLayerFourRankTwo (2 ^ n) ≤
      ∑ i : I, gWith (Q i) (2 ^ n) :=
    gWith_le_sum_of_order_cover Q (fun G hG h => by
      obtain ⟨hd, hdn⟩ := rank_bounds_of_centralThirdLayerFourRankTwo hG h
      exact ⟨⟨⟨Group.rank G, by omega⟩, hd, hdn⟩, rfl, h⟩)
  let B := twoGroupBound n / 4 - 23
  have hcert := rankTwoFourRowCertificate ⟨n, by omega⟩ hn
  have hcount (i : I) : gWith (Q i) (2 ^ n) ≤ 3 * 2 ^ B := by
    let d := i.val.val
    let k := n - d - 2
    have hd : 2 ≤ d := i.property.1
    have hdn : d + 4 ≤ n := i.property.2
    have hk : 2 ≤ k := by dsimp [k]; omega
    have hdk : (2 + k) + d = n := by dsimp [k]; omega
    obtain ⟨h₁, h₂, h₃⟩ := hcert.2 ⟨d, by omega⟩ hd hdn
    let E := rankTwoFourBranchExponents d k
    have hc := hprofile hd hk
    rw [hdk] at hc
    change gWith (Q i) (2 ^ n) ≤ 2 ^ E.1 + 2 ^ E.2.1 + 2 ^ E.2.2 at hc
    calc
      _ ≤ 2 ^ E.1 + 2 ^ E.2.1 + 2 ^ E.2.2 := hc
      _ ≤ 2 ^ B + 2 ^ B + 2 ^ B := Nat.add_le_add
        (Nat.add_le_add (Nat.pow_le_pow_right (by decide) h₁) (Nat.pow_le_pow_right (by decide) h₂))
        (Nat.pow_le_pow_right (by decide) h₃)
      _ = _ := by rw [show (3 : ℕ) = 1 + 1 + 1 by decide, Nat.add_mul, Nat.add_mul, Nat.one_mul]
  have hI : Fintype.card I ≤ n + 1 := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_fin (n + 1)]
    exact Finite.card_subtype_le _
  have hsize : Fintype.card I * 3 ≤ 2 ^ 8 :=
    (Nat.mul_le_mul_right 3 hI).trans ((Nat.mul_le_mul_right 3 (show n + 1 ≤ 52 by omega)).trans (by decide))
  have hlarge : 23 ≤ twoGroupBound n / 4 := hcert.1
  calc
    _ ≤ ∑ i : I, gWith (Q i) (2 ^ n) := hcover
    _ ≤ ∑ _i : I, 3 * 2 ^ B := Finset.sum_le_sum fun i _ => hcount i
    _ = Fintype.card I * (3 * 2 ^ B) := by simp
    _ ≤ 2 ^ 8 * 2 ^ B := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hsize
    _ = 2 ^ (twoGroupBound n / 4 - 15) := by
      rw [← pow_add]
      congr 1
      dsimp [B]
      omega

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.central_thirdLayer_four_rankTwo_classes_le_row_budget_of_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.central_thirdLayer_four_rankTwo_classes_le_row_budget_of_profile
