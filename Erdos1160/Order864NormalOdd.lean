module

public import Erdos1160.OrderFourHundredThirtyTwoInvariantThree

import Erdos1160.External.Burnside.Burnside
import Erdos1160.SolvableNormalOddOfBinaryAut
import Mathlib.Tactic.IntervalCases

/-!
# The normal odd subgroups at order 864
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

/-- Every group of order 864 has a normal subgroup of order three or nine. -/
theorem order864_normal_three_or_nine (G : FiniteGrp.{0}) (hG : Nat.card G = 864) :
    HasNormalThree G ∨ ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 9 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Group.IsSolvable G := burnside_solvable (p := 2) (q := 3) (a := 5) (b := 3) hG
  obtain ⟨N, hn, hNne, hNp⟩ :=
    exists_nontrivial_normal_prime_power_of_binary_gl_obstruction (p := 3) (a := 5) (e := 3)
      (by decide) hG (by
        intro d hd
        interval_cases d <;> decide +kernel)
  let S : Sylow 3 G := default
  let : N.Normal := hn
  have hS : Nat.card S = 3 ^ 3 :=
    (sylow_card_index_of_card_eq_prime_pow_mul S (a := 3) (k := 32) (by simpa using hG) (by decide)).1
  have hNd : Nat.card N ∣ 3 ^ 3 := hS ▸ Subgroup.card_dvd_of_le (hNp.le_sylow_of_normal S)
  obtain ⟨d, hd, hN⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hNd
  interval_cases d
  · exact (hNne (N.eq_bot_of_card_eq hN)).elim
  · exact Or.inl ⟨N, hn, hN⟩
  · exact Or.inr ⟨N, hn, hN⟩
  · exact Or.inl (normal_three_of_normal_twenty_seven_of_card_two_pow_mul G
      (a := 5) hG ⟨N, hn, hN⟩)

end Erdos1160

/-- info: 'Erdos1160.order864_normal_three_or_nine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order864_normal_three_or_nine
