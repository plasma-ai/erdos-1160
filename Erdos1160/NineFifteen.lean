module

public import Erdos1160.OddFifteenBounds
public import Erdos1160.OddNineBounds
public import Erdos1160.CumulativeFifteen
public import Erdos1160.OddParts

import Erdos1160.CumulativeEight
import Erdos1160.CumulativeNine
import Erdos1160.CumulativeTen
import Erdos1160.OrderSixteenLower
import Erdos1160.OrderSixty
import Erdos1160.OrderThirtySharp
import Erdos1160.OrderThirtySix
import Erdos1160.OrderTwicePrimeSquare
import Erdos1160.PointwiseSix
import Erdos1160.PrimeSquareAndFifteen
import Erdos1160.StrictSevenFull

/-! # The strict comparison for odd parts nine and fifteen through exponent eighteen -/

@[expose] public section

open Finset

namespace Erdos1160.NineFifteen

private theorem small {a q : ℕ} (hq : q = 9 ∨ q = 15) (ha : a ≤ 11) :
    g (2 ^ a * q) < g (2 ^ (a + 4)) := by
  by_cases h : a < 3
  · rcases hq with rfl | rfl <;> interval_cases a
    · exact lt_of_eq_of_lt g_nine (lt_of_lt_of_le (by decide) seven_le_g_sixteen)
    · exact lt_of_le_of_lt g_eighteen_le_five
        (lt_of_lt_of_le (by decide) fifty_one_le_g_thirty_two)
    · exact lt_of_le_of_lt g_thirty_six_le_fifty
        (lt_of_lt_of_le (by decide) sixty_four_le_g_sixty_four)
    · exact lt_of_eq_of_lt g_fifteen (lt_of_lt_of_le (by decide) seven_le_g_sixteen)
    · exact lt_of_le_of_lt g_thirty_le_four
        (lt_of_lt_of_le (by decide) fifty_one_le_g_thirty_two)
    · exact lt_of_le_of_lt g_sixty_le_twenty_nine
        (lt_of_lt_of_le (by decide) sixty_four_le_g_sixty_four)
  have hc : ∑ n ∈ Ico 1 (2 ^ (a + 4)), g n < g (2 ^ (a + 4)) := by
    by_cases h₁ : 11 ≤ a + 4
    · exact finiteCumulative_sixteen _ h₁ (by omega)
    have ha' : a ≤ 6 := by omega
    interval_cases a
    · exact cumulative_seven_proved
    · exact cumulative_eight_proved
    · exact cumulative_nine_lt_proved
    · exact cumulative_ten_lt_proved
  have hm : 2 ^ a * q ∈ Ico 1 (2 ^ (a + 4)) := by
    rw [mem_Ico, pow_add]
    exact ⟨Nat.mul_pos (Nat.two_pow_pos a) (by omega),
      Nat.mul_lt_mul_of_pos_left (by omega : q < 2 ^ 4) (Nat.two_pow_pos a)⟩
  exact lt_of_le_of_lt (single_le_sum (fun i _ => Nat.zero_le (g i)) hm) hc

/-- The comparison holds at the first power above each order and at every later power. -/
theorem strict {a q m : ℕ} (hq : q = 9 ∨ q = 15) (ha : a ≤ 14) (h : 2 ^ a * q ≤ 2 ^ m) :
    g (2 ^ a * q) < g (2 ^ m) := by
  have hm : a + 4 ≤ m := by
    by_contra! he
    have hle := Nat.pow_le_pow_right Nat.two_pos (show m ≤ a + 3 by omega)
    rw [pow_add] at hle
    exact (Nat.mul_lt_mul_of_pos_left (by omega : 2 ^ 3 < q) (Nat.two_pow_pos a)).not_ge
      (h.trans hle)
  apply lt_of_lt_of_le _ (g_pow_mono hm)
  by_cases hs : a ≤ 11
  · exact small hq hs
  rcases hq with rfl | rfl <;> interval_cases a
  · exact OddNine.strict36864
  · exact OddNine.strict73728
  · exact OddNine.strict147456
  · exact OddFifteen.strict61440
  · exact OddFifteen.strict122880
  · exact OddFifteen.strict245760

theorem pointwise {n m : ℕ} (hn : oddPart n = 9 ∨ oddPart n = 15) (h : n ≤ 2 ^ m)
    (hm : m ≤ 18) : g n < g (2 ^ m) := by
  have he := two_pow_mul_oddPart n
  rw [← he] at h ⊢
  apply strict hn _ h
  by_contra! ha
  have hu := (Nat.mul_le_mul (Nat.pow_le_pow_right Nat.two_pos
    (show 15 ≤ n.factorization 2 by omega)) (show 9 ≤ oddPart n by omega)).trans
      (h.trans (Nat.pow_le_pow_right Nat.two_pos hm))
  exact (by decide : ¬ 2 ^ 15 * 9 ≤ 2 ^ 18) hu

end Erdos1160.NineFifteen

/-- info: 'Erdos1160.NineFifteen.pointwise' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.NineFifteen.pointwise
