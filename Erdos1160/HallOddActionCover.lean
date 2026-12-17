module

public import Erdos1160.OddNineActionCover
public import Erdos1160.OddFifteenActionCover

/-!
# A uniform action cover at odd parts nine and fifteen
-/

@[expose] public section

namespace Erdos1160

/-- At either odd order, an image predicate covers the actions on a fixed
group of order `2 ^ n` up to conjugacy in its automorphism group. -/
theorem exists_hall_odd_action_range_predicate {N : Type*} {H : Type} [Group N] [Finite N]
    [Group H] [Finite H] {n k : ℕ} (hN : Nat.card N = 2 ^ n)
    (hH : Nat.card H = k) (hk : k = 9 ∨ k = 15) :
    ∃ A : Subgroup (MulAut N) → Prop,
      Nat.card {f : H →* MulAut N // A f.range} ≤ 2 ^ (4 * n + 8) ∧
      ∀ f : H →* MulAut N, ∃ a : MulAut N, A (((MulAut.conj a).toMonoidHom.comp f).range) := by
  rcases hk with rfl | rfl
  · obtain ⟨A, hA, hcover⟩ := exists_odd_nine_action_range_predicate hN hH
    refine ⟨A, hA.trans ?_, hcover⟩
    calc
      3 ^ (2 * n) ≤ 4 ^ (2 * n) := Nat.pow_le_pow_left (by decide) _
      _ = 2 ^ (4 * n) := by
        rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, ← mul_assoc]
        rfl
      _ ≤ 2 ^ (4 * n + 8) := Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
  · obtain ⟨A, hA, hcover⟩ := exists_odd_fifteen_action_range_predicate hN hH
    exact ⟨A, hA.trans (Nat.pow_le_pow_right (by decide) (by omega)), hcover⟩

end Erdos1160

/-- info: 'Erdos1160.exists_hall_odd_action_range_predicate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_hall_odd_action_range_predicate
