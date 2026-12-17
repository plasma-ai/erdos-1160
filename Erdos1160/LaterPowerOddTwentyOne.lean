module

public import Erdos1160.OddTwentyOneEffectiveTail

/-! # The weighted order count at odd part twenty-one -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

open Finset

/-- Every group of odd part twenty-one fits the same variable allowance. -/
theorem mul_sum_gWith_odd_twenty_one_le_of_later_power {M C m L : ℕ}
    (hpower : PowerUpperBound M C) (hm : 256≤m) (hM : 10*M≤7*m) (hbudget : 8*L*C≤2^m) :
    L*(∑ n ∈ Ico 1 (2^m), gWith (fun _ => oddPart n=21) n) ≤ g (2^m) := by
  classical
  let I := Ico 1 (2^m)
  let F (n : ℕ) (_ : FiniteGrp.{0}) := oddPart n=21
  have hrow (n : ℕ) (hn : n∈I) : L*2^m*gWith (F n) n ≤ g (2^m) := by
    by_cases h21 : oddPart n=21
    · have heq : 2^n.factorization 2*21=n := h21 ▸ two_pow_mul_oddPart n
      have hlt : 2^n.factorization 2*21<2^m := heq.symm ▸ (mem_Ico.mp hn).2
      have hle : gWith (F n) n ≤ g n :=
        Set.ncard_le_ncard (Set.image_mono (fun _ h => h.1)) (classes_finite _)
      exact (Nat.mul_le_mul_left _ hle).trans (heq ▸ mul_odd_twenty_one_order_le hpower hm hM hbudget hlt)
    · simp [F,h21,gWith]
  apply Nat.le_of_mul_le_mul_left (c := 2^m) _ (Nat.two_pow_pos m)
  calc
    _ = ∑ n ∈ I, L*2^m*gWith (F n) n := by
      rw [← Nat.mul_assoc,Nat.mul_comm (2^m) L,mul_sum]
    _ ≤ ∑ _n ∈ I, g (2^m) := sum_le_sum hrow
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Ico]
      exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)

end Erdos1160

/-- info: 'Erdos1160.mul_sum_gWith_odd_twenty_one_le_of_later_power' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_sum_gWith_odd_twenty_one_le_of_later_power
