module

public import Erdos1160.PrimeOddPartSolvable

/-!
# Divisors of orders with odd part fifteen

The powers of two and the orders with odd part three or five are solvable.
A nonsolvable quotient at odd part fifteen therefore consumes both odd primes.
-/

@[expose] public section

namespace Erdos1160

variable {G : Type*} [Group G] [Finite G] {a : ℕ}

/-- A nonsolvable group whose order divides `2 ^ a * 15` has odd part fifteen. -/
theorem exists_card_two_pow_mul_fifteen_of_dvd_of_not_solvable
    (hdiv : Nat.card G ∣ 2 ^ a * 15) (hn : ¬ Group.IsSolvable G) :
    ∃ b ≤ a, Nat.card G = 2 ^ b * 15 := by
  obtain ⟨x, d, hx, hd, hcard⟩ := exists_dvd_and_dvd_of_dvd_mul hdiv
  obtain ⟨b, hb, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hx
  obtain ⟨u, v, hu, hv, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul (show d ∣ 3 * 5 from hd)
  rcases (Nat.dvd_prime Nat.prime_three).mp hu with rfl | rfl <;>
    rcases (Nat.dvd_prime Nat.prime_five).mp hv with rfl | rfl
  · let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hp : IsPGroup 2 G := IsPGroup.of_card (by simpa only [mul_one] using hcard)
    let : Group.IsNilpotent G := hp.isNilpotent
    exact (hn inferInstance).elim
  · exact (hn (isSolvable_of_card_two_pow_mul_of_small_odd_prime
      (p := 5) (Or.inr (Or.inl rfl)) (by simpa only [one_mul] using hcard))).elim
  · exact (hn (isSolvable_of_card_two_pow_mul_of_small_odd_prime
      (p := 3) (Or.inl rfl) (by simpa only [mul_one] using hcard))).elim
  · exact ⟨b, hb, hcard⟩

/-- A normal subgroup of a group of odd part fifteen is a 2-group if
the quotient remains nonsolvable. -/
theorem exists_card_normal_two_pow_of_not_solvable_quotient (N : Subgroup G) [N.Normal]
    (hG : Nat.card G = 2 ^ a * 15) (hn : ¬ Group.IsSolvable (G ⧸ N)) :
    ∃ b ≤ a, Nat.card N = 2 ^ b := by
  have hdiv : Nat.card (G ⧸ N) ∣ 2 ^ a * 15 := by
    rw [← N.index_eq_card, ← hG]
    exact N.index_dvd_card
  obtain ⟨b, _, hQ⟩ := exists_card_two_pow_mul_fifteen_of_dvd_of_not_solvable hdiv hn
  have hmul := N.card_mul_index
  rw [N.index_eq_card, hQ, hG, ← mul_assoc] at hmul
  have heq := Nat.eq_of_mul_eq_mul_right (by decide : 0 < 15) hmul
  exact (Nat.dvd_prime_pow Nat.prime_two).mp ⟨2 ^ b, heq.symm⟩

end Erdos1160

/-- info: 'Erdos1160.exists_card_two_pow_mul_fifteen_of_dvd_of_not_solvable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_card_two_pow_mul_fifteen_of_dvd_of_not_solvable

/-- info: 'Erdos1160.exists_card_normal_two_pow_of_not_solvable_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_card_normal_two_pow_of_not_solvable_quotient
