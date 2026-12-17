module

public import Erdos1160.HigmanCount
public import Erdos1160.SmallExponents

/-!
# Cumulative comparison at exponent eleven

Horn's first 1024 entries sum to 49499127181. The cumulative
certificate leaves a separate bound of 411411299 for orders from
1025 to 2047. The Higman construction with dimensions seven and
four gives the lower bound at order 2048.
-/

@[expose] public section

open Finset
open Erdos1160.Higman

namespace Erdos1160

/-- Horn's counts through 1024 and the upper-half subtotal suffice at exponent eleven. -/
theorem cumulative_eleven_of_horn (hhorn : HornCounts)
    (hupper : ∑ n ∈ Ico 1025 2048, g n ≤ 411411299) :
    ∑ n ∈ Ico 1 (2 ^ 11), g n < g (2 ^ 11) := by
  rw [show (2 : ℕ) ^ 11 = 2048 by decide]
  have hleft : (∑ n ∈ Ico 1 1025, g n) = 49499127181 :=
    (sum_Ico_eq_sum_take (g_eq_getD hhorn) 1024 (by rw [hornTable_length])).trans
      (by decide +kernel)
  have htotal : ∑ n ∈ Ico 1 2048, g n ≤ 49910538480 := by
    rw [← sum_Ico_consecutive g (show 1 ≤ 1025 by decide) (show 1025 ≤ 2048 by decide),
      hleft]
    exact Nat.add_le_add_left hupper 49499127181
  have hcount := higman_count_exact 7 4
  have harithmetic :
      glCard 7 * glCard 4 * 49910538480 + 2 ^ 4 * 2 ^ (3 * 28) < 2 ^ (4 * 28) := by
    decide +kernel
  suffices hlow : 49910538480 < g 2048 from htotal.trans_lt hlow
  by_contra! hlow
  have hmul := Nat.mul_le_mul_left (glCard 7 * glCard 4) hlow
  have hblocked := Nat.add_le_add_right hmul (2 ^ 4 * 2 ^ (3 * 28))
  exact (not_lt_of_ge (hcount.trans hblocked)) harithmetic

/-- The first exponent above the existing Horn table checks gives the finite input at 12. -/
theorem finiteCumulative_twelve_of_horn (hhorn : HornCounts)
    (hupper : ∑ n ∈ Ico 1025 2048, g n ≤ 411411299) : FiniteCumulative 12 := by
  intro m hm11 hm12
  obtain rfl : m = 11 := by omega
  exact cumulative_eleven_of_horn hhorn hupper

end Erdos1160

/-- info: 'Erdos1160.finiteCumulative_twelve_of_horn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.finiteCumulative_twelve_of_horn
