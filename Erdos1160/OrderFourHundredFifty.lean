module

public import Erdos1160.Classes
import Erdos1160.OrderFourHundredFiftyActions
import Erdos1160.OrderFourHundredFiftySplit
import Erdos1160.OrderTwicePrimeSquare
import Erdos1160.PrimeSquareAndFifteen

/-!
# Groups of order four hundred fifty

A normal subgroup of order twenty-five has a complement of order eighteen.
The fixed kernel and complement action bound gives the group count.
-/

@[expose] public section

namespace Erdos1160

/-- At most 43200 isomorphism classes of groups have order 450. -/
theorem g_four_hundred_fifty_le : g 450 ≤ 43200 := by
  let X := classesWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 25 ∧
    ∃ Q : FiniteGrp.{0}, Nat.card Q = 18 ∧ True ∧ HasSplitPresentation N Q E) 450
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 450} ⊆ X := by
    rintro _ ⟨G, hG, rfl⟩
    obtain ⟨N, Q, hN, hQ, hs⟩ := order_four_hundred_fifty_split G hG
    exact ⟨G, ⟨hG, N, hN, Q, hQ, trivial, hs⟩, rfl⟩
  have hX := gWith_split_le_of_kernel_and_complement_bounds
    25 18 450 4320 (fun _ => True) (fun _ _ _ _ => trivial)
    (fun N Q hN hQ _ => gWith_order_four_hundred_fifty_fixed_split_le N Q hN hQ)
  calc
    g 450 ≤ X.ncard := Set.ncard_le_ncard hcover (classesWith_finite _ _)
    _ ≤ g 25 * (g 18 * 4320) := hX
    _ ≤ 43200 := by
      rw [show 25 = 5 ^ 2 by decide, g_prime_sq Nat.prime_five]
      exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right 4320 g_eighteen_le_five)

/--
info: 'Erdos1160.g_four_hundred_fifty_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms g_four_hundred_fifty_le

end Erdos1160
