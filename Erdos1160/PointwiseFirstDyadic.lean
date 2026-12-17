module

public import Erdos1160.OddParts
public import Erdos1160.PowerMonotone
public import Mathlib.Data.Nat.Log

/-!
# Reduction to the first dyadic comparison
-/

@[expose] public section

namespace Erdos1160

/-- It suffices to compare each order with nontrivial odd part to the
first power of two at least as large as that order. -/
theorem pointwise_iff_at_first_dyadic :
    (∀ n m : ℕ, 0 < n → n ≤ 2 ^ m → g n ≤ g (2 ^ m)) ↔
      (∀ a q : ℕ, 1 < q → Odd q → g (2 ^ a * q) ≤ g (2 ^ (a + Nat.clog 2 q))) := by
  constructor
  · intro h a q hq _
    apply h _ _ (Nat.mul_pos (Nat.two_pow_pos _) (by omega))
    rw [pow_add]
    exact Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide) q)
  · intro h n m hn hnm
    let a := n.factorization 2
    let q := oddPart n
    have hsplit : 2 ^ a * q = n := two_pow_mul_oddPart n
    have ho : Odd q := odd_oddPart hn.ne'
    have hpow : 2 ^ a ≤ n := hsplit ▸ Nat.le_mul_of_pos_right _ ho.pos
    have ham := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hpow.trans hnm)
    have hqle : q ≤ 2 ^ (m - a) := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos a)
      rwa [hsplit, ← pow_add, Nat.add_sub_of_le ham]
    have hfirst : a + Nat.clog 2 q ≤ m :=
      (Nat.add_le_add_left (Nat.clog_le_of_le_pow hqle) a).trans_eq (Nat.add_sub_of_le ham)
    rw [← hsplit]
    by_cases hq : q = 1
    · simpa only [hq, mul_one] using g_pow_mono ham
    · exact (h a q (by have := ho.pos; omega) ho).trans (g_pow_mono hfirst)

end Erdos1160

/-- info: 'Erdos1160.pointwise_iff_at_first_dyadic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.pointwise_iff_at_first_dyadic
