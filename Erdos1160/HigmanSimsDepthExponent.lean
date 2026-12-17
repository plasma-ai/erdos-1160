module

public import Mathlib.Algebra.BigOperators.Intervals

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The exponent of the conditional Sims code product
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open scoped BigOperators

/-- Accumulate the positive-excess code exponents and the leading exponents.
The breadth credits are booked additively, including the leading credit at
weight two when a third layer is present. -/
theorem simsDepthTransitionProductExponent
    (c A Q first rawFirst : ℕ) (h b a graded cost : ℕ → ℕ) (hb : b c = 0)
    (hfirst : first + (if 2 < c then Q * b 2 else 0) = rawFirst)
    (hcost : ∀ ξ ∈ Finset.Ico 1 (c - 1),
      cost ξ + Q * b (ξ + 2) =
        A * h (ξ + 2) + ∑ i ∈ Finset.Ico 2 (c - ξ), a i * h (i + 1 + ξ)) :
    first + (∑ t ∈ Finset.range (c - 2), cost (1 + t)) +
        (∑ i ∈ Finset.Ico 2 c, graded i) + Q * (∑ i ∈ Finset.Ico 2 c, b i) =
      rawFirst + A * (∑ j ∈ Finset.Icc 3 c, h j) +
        ∑ i ∈ Finset.Ico 2 c, (a i * (∑ j ∈ Finset.Icc (i + 2) c, h j) + graded i) := by
  by_cases hc : 3 ≤ c
  · let f (i x : ℕ) := a i * h (i + 1 + (c - x))
    have htri :
        (∑ ξ ∈ Finset.Ico 1 (c - 1), ∑ i ∈ Finset.Ico 2 (c - ξ), a i * h (i + 1 + ξ)) =
          ∑ i ∈ Finset.Ico 2 c, a i * (∑ j ∈ Finset.Icc (i + 2) c, h j) := by
      calc
        _ = ∑ ξ ∈ Finset.Ico 1 (c - 1), ∑ i ∈ Finset.Ico 2 (c - ξ), f i (c - ξ) := by
          apply Finset.sum_congr rfl
          intro ξ hξ
          have hlt := (Finset.mem_Ico.mp hξ).2
          simp only [f, show c - (c - ξ) = ξ by omega]
        _ = ∑ x ∈ Finset.Ico 2 c, ∑ i ∈ Finset.Ico 2 x, f i x := by
          have hr := Finset.sum_Ico_reflect (fun x => ∑ i ∈ Finset.Ico 2 x, f i x) 1
            (m := c - 1) (n := c) (by omega)
          simpa only [show c + 1 - (c - 1) = 2 by omega, Nat.add_sub_cancel] using hr
        _ = ∑ i ∈ Finset.Ico 2 c, ∑ x ∈ Finset.Ico (i + 1) c, f i x :=
          (Finset.sum_Ico_Ico_comm' 2 c f).symm
        _ = _ := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
          calc
            _ = ∑ x ∈ Finset.Ico (i + 1) c, a i * h (i + 1 + c - x) := by
              apply Finset.sum_congr rfl
              intro x hx
              have hxc := (Finset.mem_Ico.mp hx).2
              simp only [f, show i + 1 + (c - x) = i + 1 + c - x by omega]
            _ = _ := by
              have hr := Finset.sum_Ico_reflect (fun j => a i * h j) (i + 1)
                (m := c) (n := i + 1 + c) (by omega)
              simpa only [show i + 1 + c + 1 - c = i + 2 by omega,
                show i + 1 + c + 1 - (i + 1) = c + 1 by omega,
                Finset.Ico_add_one_right_eq_Icc] using hr
    have hshift (g : ℕ → ℕ) :
        (∑ ξ ∈ Finset.Ico 1 (c - 1), g (ξ + 2)) = ∑ j ∈ Finset.Icc 3 c, g j := by
      rw [Finset.sum_Ico_add' g 1 (c - 1) 2, show c - 1 + 2 = c + 1 by omega,
        Finset.Ico_add_one_right_eq_Icc]
    have hsum := Finset.sum_congr rfl hcost
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    rw [hshift b, hshift h, htri] at hsum
    have hrows :
        (∑ ξ ∈ Finset.Ico 1 (c - 1), cost ξ) =
          ∑ t ∈ Finset.range (c - 2), cost (1 + t) := by
      rw [Finset.sum_Ico_eq_sum_range, show c - 1 - 1 = c - 2 by omega]
    rw [hrows] at hsum
    have hbtop : (∑ j ∈ Finset.Icc 3 c, b j) = ∑ j ∈ Finset.Ico 3 c, b j := by
      rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_succ_top hc, hb, add_zero]
    have hcredit : Q * (∑ i ∈ Finset.Ico 2 c, b i) =
        Q * b 2 + Q * (∑ j ∈ Finset.Icc 3 c, b j) := by
      rw [Finset.sum_eq_sum_Ico_succ_bot (show 2 < c by omega) b, hbtop, Nat.mul_add]
    rw [ite_eq_left (show 2 < c by omega)] at hfirst
    rw [hcredit, Finset.sum_add_distrib]
    omega
  · have hc' : c ≤ 2 := by omega
    have hi : Finset.Ico 2 c = ∅ := Finset.Ico_eq_empty_of_le hc'
    have hj : Finset.Icc 3 c = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
    simpa [hi, hj, Nat.sub_eq_zero_of_le hc', not_lt_of_ge hc'] using hfirst

end Erdos1160.Higman
