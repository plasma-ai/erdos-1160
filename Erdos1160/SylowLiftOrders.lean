module

public import Erdos1160.SylowLiftFamily

/-! # Strict comparisons for five odd parts -/

@[expose] public section

namespace Erdos1160.SylowLift

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

private theorem families {u : ℕ} (hu : u ∈ ({33, 39, 51, 55, 57} : Finset ℕ)) :
    ∃ p q, u = p * q ∧ Family p q := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl
  · exact ⟨11, 3, rfl, by decide +kernel⟩
  · exact ⟨13, 3, rfl, by decide +kernel⟩
  · exact ⟨17, 3, rfl, by decide +kernel⟩
  · exact ⟨11, 5, rfl, by decide +kernel⟩
  · exact ⟨19, 3, rfl, by decide +kernel⟩

theorem interval {a m u : ℕ} (hu : u ∈ ({33, 39, 51, 55, 57} : Finset ℕ))
    (ha : a ≤ 12) (hm : 16 ≤ m) (hn : 2 ^ a * u ≤ 2 ^ m) :
    g (2 ^ a * u) < g (2 ^ m) := by
  have hgt : 2 ^ 5 < u := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    omega
  have hlt : 2 ^ (a + 5) < 2 ^ m := by
    rw [pow_add]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hgt (by positivity)) hn
  have he := (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp hlt
  obtain ⟨p, q, rfl, hf⟩ := families hu
  exact comparison hf ha hm (by omega)

end Erdos1160.SylowLift

/-- info: 'Erdos1160.SylowLift.interval' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SylowLift.interval
