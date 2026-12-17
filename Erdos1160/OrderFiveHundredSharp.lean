module

public import Erdos1160.Classes

import Erdos1160.OrderFourAndSix
import Erdos1160.OrderOneTwentyFiveCount
import Erdos1160.PrimePowerSylowSplitCount
import Erdos1160.QuinaryFrattini

/-!
# The group count at order 500

The order-125 Sylow subgroup is normal and has at most five isomorphism
classes. The order-four complement acts through a Sylow two-subgroup
of the kernel automorphism group.
-/

@[expose] public section

namespace Erdos1160

/-- There are at most 163840 isomorphism classes at order 500. -/
theorem g_five_hundred_le_163840 : g 500 ≤ 163840 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcount (d : ℕ) (hd : d ∣ 2 ^ 2) (hm : d ≡ 1 [MOD 5]) : d = 1 := by
    have hle := Nat.le_of_dvd (by decide : 0 < 2 ^ 2) hd
    change d % 5 = 1 % 5 at hm
    omega
  have h := g_prime_pow_mul_prime_pow_le_of_sylow_aut (p := 5) (q := 2) (a := 3) (b := 2) (B := 128)
    (by decide) (by decide) hcount (fun _ hP S => card_sylow_two_mulAut_order_one_hundred_twenty_five_le hP S)
  change g 500 ≤ g 125 * (g 4 * 128 ^ 2) at h
  rw [g_four] at h
  exact h.trans (Nat.mul_le_mul_right (2 * 128 ^ 2) g_one_hundred_twenty_five_le_five)

end Erdos1160

/-- info: 'Erdos1160.g_five_hundred_le_163840' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_five_hundred_le_163840
