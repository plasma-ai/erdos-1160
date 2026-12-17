module

public import Erdos1160.HigmanSimsFinite8192Endpoint
public import Erdos1160.LaterPowerBoundedKernelJoin
public import Erdos1160.LaterPowerSolvableRemainder

/-! # Strict induction from the finite complement cutoff -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

open Finset

/-- The finite prefix and the weighted count outside the proved families
suffice for the strict cumulative comparison from exponent seven. -/
theorem sum_from_seven_of_finite_complement_prefix_and_bounded_kernel_remainder
    (hseed : FiniteCumulative 445536)
    (hout : ∀ m, 445536≤m → FiniteCumulative m →
      NarrowedLargeOddPartAfterFamilyAt (LaterPowerBoundedKernelFamily m) m) :
    ∀ m, 7≤m → ∑ n ∈ Ico 1 (2^m), g n < g (2^m) :=
  sum_from_seven_of_later_power_and_bounded_kernel_remainder
    powerUpperBound_finite_complement_endpoint (by decide) (by decide) (by decide) hseed hout

/-- The improved finite power estimate leaves a prefix through exponent 65535
and the same weighted complement of the proved group families. -/
theorem sum_from_seven_of_finite_8192_prefix_and_bounded_kernel_remainder
    (hseed : FiniteCumulative 65536)
    (hout : ∀ m, 65536≤m → FiniteCumulative m →
      NarrowedLargeOddPartAfterFamilyAt (LaterPowerBoundedKernelFamily m) m) :
    ∀ m, 7≤m → ∑ n ∈ Ico 1 (2^m), g n < g (2^m) :=
  sum_from_seven_of_later_power_and_bounded_kernel_remainder
    powerUpperBound_finite_8192_endpoint (by decide) (by decide) (by decide) hseed hout

/-- Only the finite prefix and the weighted nonsolvable count outside the
proved binary-kernel families remain at the smaller cutoff. -/
theorem sum_from_seven_of_finite_8192_prefix_and_nonsolvable_bounded_kernel_remainder
    (hseed : FiniteCumulative 60858)
    (hout : ∀ m, 60858≤m → FiniteCumulative m →
      NarrowedLargeOddPartAfterFamilyAt (fun n G => LaterPowerBoundedKernelFamily m n G ∨ Group.IsSolvable G) m) :
    ∀ m, 7≤m → ∑ n ∈ Ico 1 (2^m), g n < g (2^m) :=
  sum_from_seven_of_later_power_and_nonsolvable_bounded_kernel_remainder
    powerUpperBound_finite_8192_endpoint (by decide) (by decide) (by decide) hseed hout

end Erdos1160

/-- info: 'Erdos1160.sum_from_seven_of_finite_complement_prefix_and_bounded_kernel_remainder' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.sum_from_seven_of_finite_complement_prefix_and_bounded_kernel_remainder

/-- info: 'Erdos1160.sum_from_seven_of_finite_8192_prefix_and_bounded_kernel_remainder' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.sum_from_seven_of_finite_8192_prefix_and_bounded_kernel_remainder

/-- info: 'Erdos1160.sum_from_seven_of_finite_8192_prefix_and_nonsolvable_bounded_kernel_remainder' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.sum_from_seven_of_finite_8192_prefix_and_nonsolvable_bounded_kernel_remainder
