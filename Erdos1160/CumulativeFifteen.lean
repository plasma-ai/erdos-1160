module

public import Erdos1160.BinaryExponentPointwise
public import Erdos1160.Order20160Conclusion

/-! # The pointwise and cumulative comparisons through exponent fifteen -/

public section

namespace Erdos1160

theorem finiteCumulative_sixteen : FiniteCumulative 16 := by
  intro m hm hlt
  by_cases h : m < 15
  · exact finiteCumulative_fifteen m hm h
  have he : m = 15 := by omega
  subst m
  exact FiniteRange.cumulative_fifteen_strict

theorem pointwise_le_fifteen {n m : ℕ} (hn : 0 < n) (hnm : n ≤ 2 ^ m)
    (hm : m ≤ 15) : g n ≤ g (2 ^ m) := by
  rcases hm.lt_or_eq with hlt | rfl
  · exact pointwise_le_fourteen hn hnm (by omega)
  rcases hnm.lt_or_eq with hlt | rfl
  · exact (FiniteRange.pointwise_fifteen_strict hn hlt).le
  · exact le_rfl

end Erdos1160

/-- info: 'Erdos1160.finiteCumulative_sixteen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.finiteCumulative_sixteen

/-- info: 'Erdos1160.pointwise_le_fifteen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.pointwise_le_fifteen
