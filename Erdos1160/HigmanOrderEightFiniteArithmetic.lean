module

public import Erdos1160.HigmanThirdLayerRankOneUnion
public import Erdos1160.TwoGroupTable

import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- The possible generating ranks for an order-eight chart. -/
abbrev OrderEightFiniteRank (n m : ℕ) :=
  {d : Fin (n + 1) // m ≤ d.val ∧ d.val + m + 3 ≤ n}

/-- Sum the fixed generating-rank allowances of an order-eight chart cover. -/
theorem gWith_orderEightChartCover_le_weighted (n m : ℕ) (E : ℕ → ℕ)
    (P : FiniteGrp.{0} → Prop) (Q : ℕ → ℕ → FiniteGrp.{0} → Prop)
    (hcover : ∀ G : FiniteGrp.{0}, Nat.card G = 2 ^ n → P G →
      ∃ d k : ℕ, d + k + 3 = n ∧ m ≤ d ∧ m ≤ k ∧ Q d k G)
    (hcount : ∀ d k : ℕ, d + k + 3 = n → m ≤ d → m ≤ k →
      gWith (Q d k) (2 ^ ((3 + k) + d)) ≤ 2 ^ E d) :
    gWith P (2 ^ n) ≤ ∑ i : OrderEightFiniteRank n m, 2 ^ E i.val.val := by
  classical
  let I := OrderEightFiniteRank n m
  let C (i : I) := Q i.val.val (n - i.val.val - 3)
  have hsum := gWith_le_sum_of_order_cover C (n := 2 ^ n) (P := P) (fun G hG hP => by
    obtain ⟨d, k, hdk, hd, hk, h⟩ := hcover G hG hP
    let i : I := ⟨⟨d, by omega⟩, hd, by change d + m + 3 ≤ n; omega⟩
    refine ⟨i, ?_⟩
    change Q d (n - d - 3) G
    rwa [show n - d - 3 = k by omega])
  apply hsum.trans (Finset.sum_le_sum ?_)
  intro i _
  let d := i.val.val
  let k := n - d - 3
  have hdm : d + m + 3 ≤ n := i.property.2
  have hk : m ≤ k := by dsimp [k]; omega
  have hdk : d + k + 3 = n := by dsimp [k]; omega
  have horder : (3 + k) + d = n := by omega
  have h := hcount d k hdk i.property.1 hk
  rwa [horder] at h

/-- Summing an order-eight chart cover at exponents at most 51 costs six bits. -/
theorem gWith_orderEightChartCover_le_finite (n m E : ℕ) (hn : n ≤ 51)
    (P : FiniteGrp.{0} → Prop) (Q : ℕ → ℕ → FiniteGrp.{0} → Prop)
    (hcover : ∀ G : FiniteGrp.{0}, Nat.card G = 2 ^ n → P G →
      ∃ d k : ℕ, d + k + 3 = n ∧ m ≤ d ∧ m ≤ k ∧ Q d k G)
    (hcount : ∀ d k : ℕ, d + k + 3 = n → m ≤ d → m ≤ k →
      gWith (Q d k) (2 ^ ((3 + k) + d)) ≤ 2 ^ E) :
    gWith P (2 ^ n) ≤ 2 ^ (E + 6) := by
  classical
  let I := OrderEightFiniteRank n m
  have hI : Fintype.card I ≤ 2 ^ 6 := by
    have h := Fintype.card_le_of_injective (Subtype.val : I → Fin (n + 1)) Subtype.val_injective
    rw [Fintype.card_fin] at h
    exact h.trans (show n + 1 ≤ 2 ^ 6 by omega)
  calc
    _ ≤ ∑ _i : I, 2 ^ E := gWith_orderEightChartCover_le_weighted n m (fun _ => E) P Q hcover hcount
    _ = (2 : ℕ) ^ E * Fintype.card I := by simp [Nat.mul_comm]
    _ ≤ (2 : ℕ) ^ E * 2 ^ 6 := Nat.mul_le_mul_left _ hI
    _ = _ := (pow_add _ _ _).symm

/-- The exponent of an order-eight chart from its first scalar pairing, an
additional Jacobi saving, and the number of bits in the other two actions. -/
def orderEightJointChartExponent (d k r s a : ℕ) : ℕ :=
  let D := d * (d + 1) / 2
  k * D - (d.choose 3 - (d - r).choose 3) - s + 3 * D + 3 * k + a

def fastOrderEightJointChartExponent (d k r s a : ℕ) : ℕ :=
  let D := d * (d + 1) / 2
  k * D - (d.descFactorial 3 / 6 - (d - r).descFactorial 3 / 6) - s + 3 * D + 3 * k + a

theorem orderEightJointChartExponent_eq (d k r s a : ℕ) :
    orderEightJointChartExponent d k r s a = fastOrderEightJointChartExponent d k r s a := by
  simp only [orderEightJointChartExponent, fastOrderEightJointChartExponent,
    Nat.choose_eq_descFactorial_div_factorial]
  rfl

private theorem orderEightRankThreeFiniteCertificate :
    ∀ n : Fin 52, 47 ≤ n.val → ∀ d : Fin 52, 3 ≤ d.val → d.val + 6 ≤ n.val →
      let k := n.val - d.val - 3
      fastOrderEightJointChartExponent d.val k 3 ((d.val - 1) * (d.val - 2) / 2)
        (6 * (d.val + k)) + 199 ≤ twoGroupBound n.val / 4 ∧
      fastOrderEightJointChartExponent d.val k 3 0 (6 * d.val) + 199 ≤ twoGroupBound n.val / 4 := by
  decide +kernel

/-- Both fixed-dimension scalar rank-three counts fit the same allowance. -/
theorem orderEightRankThreeExponent_le {n d k : ℕ} (hlo : 47 ≤ n) (hhi : n ≤ 51)
    (hsum : d + k + 3 = n) (hd : 3 ≤ d) (hk : 3 ≤ k) :
    orderEightJointChartExponent d k 3 ((d - 1).choose 2) (6 * (d + k)) + 199 ≤
      twoGroupBound n / 4 ∧
    orderEightJointChartExponent d k 3 0 (6 * d) + 199 ≤ twoGroupBound n / 4 := by
  have hd' : d < 52 := by omega
  have h := orderEightRankThreeFiniteCertificate ⟨n, by omega⟩ hlo ⟨d, hd'⟩ hd (by change d + 6 ≤ n; omega)
  change fastOrderEightJointChartExponent d (n - d - 3) 3 ((d - 1) * (d - 2) / 2)
    (6 * (d + (n - d - 3))) + 199 ≤ twoGroupBound n / 4 ∧
    fastOrderEightJointChartExponent d (n - d - 3) 3 0 (6 * d) + 199 ≤
      twoGroupBound n / 4 at h
  simpa only [show n - d - 3 = k by omega, ← orderEightJointChartExponent_eq,
    Nat.choose_two_right, show d - 1 - 1 = d - 2 by omega] using h

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_orderEightChartCover_le_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_orderEightChartCover_le_finite

/-- info: 'Erdos1160.Higman.orderEightRankThreeExponent_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.orderEightRankThreeExponent_le
