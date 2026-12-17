module

public import Erdos1160.PrimeOddPartAffine

import Erdos1160.OddPartTwoPrimesGeneration

/-!
# Generating nonsolvable groups whose odd part is three times a prime
-/

@[expose] public section

namespace Erdos1160

/-- The Sylow two subgroup and the Sylow subgroup of the larger odd prime
generate a nonsolvable group of order `2 ^ u * (3 * p)`. -/
theorem sylow_prime_sup_sylow_two_eq_top_of_nonsolvable_three_mul_prime
    {Q : Type*} [Group Q] [Finite Q] {u p : ℕ}
    [Fact (Nat.Prime 2)] [Fact p.Prime]
    (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (hQ : Nat.card Q = 2 ^ u * (3 * p)) (hn : ¬ Group.IsSolvable Q)
    (P : Sylow 2 Q) (D : Sylow p Q) :
    (D : Subgroup Q) ⊔ (P : Subgroup Q) = ⊤ := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hp : p.Prime := Fact.out
  have hptwo := hp.two_le
  have h3p : 3 < p := by omega
  exact sylow_prime_sup_sylow_two_eq_top_of_nonsolvable_prime_times_prime_power
    (r := 3) (v := 1) (by decide) h3p (by simpa only [pow_one] using hQ) hn P D

end Erdos1160

/--
info: 'Erdos1160.sylow_prime_sup_sylow_two_eq_top_of_nonsolvable_three_mul_prime' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.sylow_prime_sup_sylow_two_eq_top_of_nonsolvable_three_mul_prime
