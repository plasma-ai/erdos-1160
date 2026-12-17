module

public import Erdos1160.HigmanOrderEightFiniteArithmetic

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- The two exceptional generating ranks use a larger fixed-rank allowance. -/
def orderEightRankTwoLeadingAllowance (n d : ℕ) : ℕ :=
  if d = 32 ∨ d = 33 then twoGroupBound n / 4 - 8 else twoGroupBound n / 4 - 15

private theorem orderEightRankTwoFiniteCertificate :
    ∀ n : Fin 52, 47 ≤ n.val → ∀ d : Fin 52, 2 ≤ d.val → d.val + 5 ≤ n.val →
      let k := n.val - d.val - 3
      fastOrderEightJointChartExponent d.val k 2 ((d.val - 1) * (d.val - 2) / 2)
        (6 * (d.val + k)) + 16 ≤ twoGroupBound n.val / 4 ∧
      fastOrderEightJointChartExponent d.val k 2 (2 * (d.val - 3)) (4 * min 6 d.val) + 16 ≤
        twoGroupBound n.val / 4 ∧
      fastOrderEightJointChartExponent d.val k 2 0 8 ≤
        orderEightRankTwoLeadingAllowance n.val d.val := by
  decide +kernel

/-- Rank-two exterior actions and normalized nonzero tail actions fit the
uniform allowance. The leading rectangle has a rank-dependent allowance. -/
theorem orderEightRankTwoExponent_le {n d k : ℕ} (hlo : 47 ≤ n) (hhi : n ≤ 51)
    (hsum : d + k + 3 = n) (hd : 2 ≤ d) (hk : 2 ≤ k) :
    orderEightJointChartExponent d k 2 ((d - 1).choose 2) (6 * (d + k)) + 16 ≤
      twoGroupBound n / 4 ∧
    orderEightJointChartExponent d k 2 (2 * (d - 3)) (4 * min 6 d) + 16 ≤ twoGroupBound n / 4 ∧
    orderEightJointChartExponent d k 2 0 8 ≤ orderEightRankTwoLeadingAllowance n d := by
  have hd' : d < 52 := by omega
  have h := orderEightRankTwoFiniteCertificate ⟨n, by omega⟩ hlo ⟨d, hd'⟩ hd
    (by change d + 5 ≤ n; omega)
  change fastOrderEightJointChartExponent d (n - d - 3) 2 ((d - 1) * (d - 2) / 2)
    (6 * (d + (n - d - 3))) + 16 ≤ twoGroupBound n / 4 ∧
    fastOrderEightJointChartExponent d (n - d - 3) 2 (2 * (d - 3)) (4 * min 6 d) + 16 ≤
      twoGroupBound n / 4 ∧
    fastOrderEightJointChartExponent d (n - d - 3) 2 0 8 ≤ orderEightRankTwoLeadingAllowance n d at h
  simpa only [show n - d - 3 = k by omega, ← orderEightJointChartExponent_eq,
    Nat.choose_two_right, show d - 1 - 1 = d - 2 by omega] using h

private theorem card_orderEightRank_filter_le_one (n m a : ℕ) :
    (Finset.univ.filter fun i : OrderEightFiniteRank n m => i.val.val = a).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  apply Subtype.ext
  apply Fin.ext
  exact (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm

/-- The weighted sum of fixed-rank leading-rectangle allowances uses at most
two exceptional terms and 64 smaller terms. -/
theorem sum_orderEightRankTwoLeadingAllowance_le {n : ℕ} (hlo : 47 ≤ n) (hhi : n ≤ 51) :
    (∑ i : OrderEightFiniteRank n 2, 2 ^ orderEightRankTwoLeadingAllowance n i.val.val) ≤
      2 ^ (twoGroupBound n / 4 - 7) + 2 ^ (twoGroupBound n / 4 - 9) := by
  classical
  let I := OrderEightFiniteRank n 2
  let b := twoGroupBound n / 4
  have hb : 15 ≤ b := by
    have h : ∀ n : Fin 52, 47 ≤ n.val → 15 ≤ twoGroupBound n.val / 4 := by decide +kernel
    exact h ⟨n, by omega⟩ hlo
  have hI : Fintype.card I ≤ 2 ^ 6 := by
    have h := Fintype.card_le_of_injective (Subtype.val : I → Fin (n + 1)) Subtype.val_injective
    rw [Fintype.card_fin] at h
    exact h.trans (show n + 1 ≤ 2 ^ 6 by omega)
  have hOne (a : ℕ) : (∑ i : I, if i.val.val = a then 2 ^ (b - 8) else 0) ≤ 2 ^ (b - 8) := by
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul]
    exact (Nat.mul_le_mul_right _ (card_orderEightRank_filter_le_one n 2 a)).trans_eq (Nat.one_mul _)
  have hconst : (∑ _i : I, 2 ^ (b - 15)) ≤ 2 ^ (b - 9) := by
    calc
      _ = (2 : ℕ) ^ (b - 15) * Fintype.card I := by simp [Nat.mul_comm]
      _ ≤ (2 : ℕ) ^ (b - 15) * 2 ^ 6 := Nat.mul_le_mul_left _ hI
      _ = _ := by rw [← pow_add, show b - 15 + 6 = b - 9 by omega]
  calc
    _ ≤ ∑ i : I, ((if i.val.val = 32 then 2 ^ (b - 8) else 0) +
      (if i.val.val = 33 then 2 ^ (b - 8) else 0) + 2 ^ (b - 15)) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases h₃₂ : i.val.val = 32 <;> by_cases h₃₃ : i.val.val = 33 <;>
        simp [orderEightRankTwoLeadingAllowance, h₃₂, h₃₃, b]
    _ ≤ 2 ^ (b - 8) + 2 ^ (b - 8) + 2 ^ (b - 9) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      exact Nat.add_le_add (Nat.add_le_add (hOne 32) (hOne 33)) hconst
    _ = _ := by
      change 2 ^ (b - 8) + 2 ^ (b - 8) + 2 ^ (b - 9) = 2 ^ (b - 7) + 2 ^ (b - 9)
      rw [show b - 7 = (b - 8) + 1 by omega, pow_succ, Nat.mul_two]

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.sum_orderEightRankTwoLeadingAllowance_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.sum_orderEightRankTwoLeadingAllowance_le
