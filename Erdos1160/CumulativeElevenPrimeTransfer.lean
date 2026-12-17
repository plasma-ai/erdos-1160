module

public import Erdos1160.PrimeTransferSplitCount

import all Erdos1160.CumulativeTenPrimeTransfer
import Erdos1160.FullIndexPrimeSylowFixed
import Erdos1160.OrderFortyFive
import Erdos1160.OrderHundred
import Erdos1160.OrderNinety
import Erdos1160.OrderOneHundredEight
import Erdos1160.OrderOneHundredFive
import Erdos1160.OrderSeventyTwo

/-!
# Seven upper-half counts from prime-order Sylow transfer

In four cases the normal complement has a characteristic subgroup of
prime order. In the other three cases the fixed-point congruence forces
the Sylow action on the complement to be trivial.
-/

@[expose] public section

open Finset

namespace Erdos1160

private theorem g_1485_le : g 1485 ≤ 58320 := by
  have h135 : g 135 ≤ 135 := by
    simpa only [Nat.reduceMul] using
      g_bound_of_prime_cofactor (p := 5) (m := 27) (C := 5)
        Nat.prime_five (by decide) (by decide) (by decide +kernel) g_twenty_seven.le
  have h297 : g 297 ≤ 135 := by
    simpa only [Nat.reduceMul] using
      g_bound_of_prime_cofactor (p := 11) (m := 27) (C := 5)
        (by decide) (by decide) (by decide) (by decide +kernel) g_twenty_seven.le
  have h := g_le_of_prime_transfer (p := 11) (q := 5) (m := 135) (k := 27) (t := 297)
    (by decide) Nat.prime_five (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact h.trans (Nat.add_le_add (Nat.mul_le_mul_left 135 h135) (Nat.mul_le_mul_left 297 h297))

private theorem g_1530_le : g 1530 ≤ 76950 := by
  have h765 : g 765 ≤ 90 := by
    simpa only [Nat.reduceMul] using
      g_bound_of_prime_cofactor (p := 17) (m := 45) (C := 2)
        (by decide) (by decide) (by decide) (by decide +kernel) g_forty_five_le_two
  have h := g_le_of_prime_transfer (p := 2) (q := 17) (m := 765) (k := 45) (t := 90)
    Nat.prime_two (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact h.trans (Nat.add_le_add (Nat.mul_le_mul_left 765 h765)
    (Nat.mul_le_mul_left 90 g_ninety_le_ninety))

private theorem g_1638_le : g 1638 ≤ 940086 := by
  have h63 : g 63 ≤ 18 := by
    simpa only [Nat.reduceMul] using
      g_bound_of_prime_cofactor (p := 7) (m := 9) (C := 2)
        Nat.prime_seven (by decide) (by decide) (by decide +kernel) g_nine.le
  have h819 : g 819 ≤ 1134 := by
    simpa only [Nat.reduceMul] using
      g_bound_of_prime_cofactor (p := 13) (m := 63) (C := 18)
        (by decide) (by decide) (by decide) (by decide +kernel) h63
  have h126 : g 126 ≤ 90 := by
    simpa only [Nat.reduceMul] using
      g_bound_of_prime_cofactor (p := 7) (m := 18) (C := 5)
        Nat.prime_seven (by decide) (by decide) (by decide +kernel) g_eighteen_le_five
  have h := g_le_of_prime_transfer (p := 2) (q := 13) (m := 819) (k := 63) (t := 126)
    Nat.prime_two (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact h.trans (Nat.add_le_add (Nat.mul_le_mul_left 819 h819) (Nat.mul_le_mul_left 126 h126))

private theorem g_1785_le : g 1785 ≤ 24066 := by
  have h21 : g 21 ≤ 3 := by
    simpa only [g_prime Nat.prime_three, Nat.reduceMul] using
      g_prime_mul_le_of_lt Nat.prime_seven (m := 3) (by decide) (by decide)
  have h357 : g 357 ≤ 63 := by
    simpa only [Nat.reduceMul] using
      g_bound_of_prime_cofactor (p := 17) (m := 21) (C := 3)
        (by decide) (by decide) (by decide) (by decide +kernel) h21
  have h := g_le_of_prime_transfer (p := 5) (q := 17) (m := 357) (k := 21) (t := 105)
    Nat.prime_five (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact h.trans (Nat.add_le_add (Nat.mul_le_mul_left 357 h357)
    (Nat.mul_le_mul_left 105 g_one_hundred_five_le_fifteen))

private theorem g_prime_mul_le_of_transfer_fixed {p m q a k : ℕ}
    (hp : p.Prime) (hm : 0 < m) (hcop : p.Coprime m) (hq : q.Prime)
    (hmq : m = q ^ a * k) (hqk : ¬ q ∣ k) (hpk : ¬ p ∣ k)
    (hctrl : ∀ d : Fin (m + 1), d.val ∣ m → d.val ≡ 1 [MOD p] →
      d.val = 1 ∨ (p * (m / d.val)).Coprime (p - 1))
    (hqfix : ∀ d : Fin (q ^ a + 1), d.val ∣ q ^ a → d.val ≡ q ^ a [MOD p] → d.val = q ^ a)
    (hmfix : ∀ d : Fin (m + 1), d.val ∣ m → d.val ≡ m [MOD p] → q ^ a ∣ d.val → d.val = m) :
    g (p * m) ≤ (m + 1) * g m := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  apply g_prime_mul_le_of_sylow_transfer_aut_bound hp hm hcop hctrl (by decide)
  intro N hN S
  let φ : S →* MulAut N := S.toSubgroup.subtype
  have hφ := prime_action_eq_one_of_sylow_fixed φ S.isPGroup' hN hm hmq hqk hpk hqfix hmfix
  apply Finite.card_le_one_iff_subsingleton.mpr
  refine ⟨fun x y => Subtype.ext ?_⟩
  change φ x = φ y
  rw [hφ]
  rfl

private theorem g_1188_le : g 1188 ≤ 56571 := by
  have h := g_prime_mul_le_of_transfer_fixed (p := 11) (m := 108) (q := 2) (a := 2) (k := 27)
    (by decide) (by decide) (by decide) Nat.prime_two (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact h.trans (Nat.mul_le_mul_left _ g_one_hundred_eight_le_519)

private theorem g_1656_le : g 1656 ≤ 21243 := by
  have h := g_prime_mul_le_of_transfer_fixed (p := 23) (m := 72) (q := 2) (a := 3) (k := 9)
    (by decide) (by decide) (by decide) Nat.prime_two (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact h.trans (Nat.mul_le_mul_left _ g_seventy_two_le_two_hundred_ninety_one)

private theorem g_1900_le : g 1900 ≤ 30300 := by
  have h := g_prime_mul_le_of_transfer_fixed (p := 19) (m := 100) (q := 2) (a := 2) (k := 25)
    (by decide) (by decide) (by decide) Nat.prime_two (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact h.trans (Nat.mul_le_mul_left _ g_hundred_le_three_hundred)

/-- Seven orders with bounds from prime-order Sylow transfer. -/
def cumulativeElevenPrimeTransferOrders : Finset ℕ :=
  {1188, 1485, 1530, 1638, 1656, 1785, 1900}

/-- The seven transfer orders contribute at most 1207536 classes. -/
theorem cumulative_eleven_prime_transfer_subtotal_le :
    (∑ n ∈ cumulativeElevenPrimeTransferOrders, g n) ≤ 1207536 := by
  have h1188 := g_1188_le
  have h1485 := g_1485_le
  have h1530 := g_1530_le
  have h1638 := g_1638_le
  have h1656 := g_1656_le
  have h1785 := g_1785_le
  have h1900 := g_1900_le
  simp [cumulativeElevenPrimeTransferOrders, sum_insert]
  omega

/--
info: 'Erdos1160.cumulative_eleven_prime_transfer_subtotal_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cumulative_eleven_prime_transfer_subtotal_le

end Erdos1160
