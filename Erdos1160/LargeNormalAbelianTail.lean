module

public import Erdos1160.AbelianProductCount
public import Erdos1160.LargeOddPartKernelProductBudget
public import Erdos1160.NormalAbelianHall

@[expose] public section

open Finset

namespace Erdos1160

/-- For odd part at least seventeen, normal abelian odd Hall classes fit
any fixed share of the dyadic count above the stated cutoff. -/
theorem mul_sum_large_normal_abelian_classes_le {M C m L : ℕ}
    (hpower : PowerUpperBound M C) (hm : 40 ≤ m) (hM : M + 4 ≤ m)
    (hbudget : L * C ≤ 2 ^ m) :
    L * (∑ n ∈ Ico 1 (2 ^ m) with 17 ≤ oddPart n,
      gWith (HasNormalAbelian (oddPart n)) n) ≤ g (2 ^ m) := by
  apply mul_sum_large_classes_le_of_kernel_product_bound hpower _ hm hM hbudget
  intro a b _ hb
  have hoddPart : oddPart (b * 2 ^ a) = b := by
    rw [mul_comm b _, oddPart, Nat.ordCompl_pow_mul_of_not_dvd a Nat.prime_two hb.not_two_dvd_nat]
  rw [hoddPart]
  calc
    _ ≤ gWith IsAbelian b * (g (2 ^ a) * b ^ (2 * a)) :=
      normal_abelian_hall_classes_le a hb
    _ ≤ b ^ 2 * (g (2 ^ a) * b ^ (2 * a)) :=
      Nat.mul_le_mul_right _ (gWith_abelian_le_sq b)
    _ = _ := by rw [pow_add]; ac_rfl

end Erdos1160

/-- info: 'Erdos1160.mul_sum_large_normal_abelian_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_sum_large_normal_abelian_classes_le
