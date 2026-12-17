module

public import Erdos1160.PrimeSquareSylowSplitCount

/-!
# Two products of prime squares

The Sylow subgroup for the larger prime is normal at orders 441 and 484.
The prime-square action count bounds the number of groups at each order.
-/

@[expose] public section

namespace Erdos1160

/-- At most 324 isomorphism classes have order 441. -/
theorem g_four_hundred_forty_one_le : g 441 ≤ 324 := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  apply g_prime_sq_mul_prime_sq_le_of_sylow_aut (p := 7) (q := 3) (b := 9)
    (by decide) (by decide)
  · intro d hd hm
    have hle := Nat.le_of_dvd (by decide : 0 < 3 ^ 2) hd
    change d % 7 = 1 % 7 at hm
    have h : d = 1 ∨ d = 8 := by omega
    rcases h with rfl | rfl
    · rfl
    · exact ((by decide : ¬ 8 ∣ 3 ^ 2) hd).elim
  · intro N hN S
    have hd := card_sylow_mulAut_prime_square_dvd Nat.prime_seven hN S
    have hpart : (3 : ℕ) ^ ((7 ^ 2 - 1) * (7 ^ 2 - 7)).factorization 3 = 9 := by decide +kernel
    rw [hpart] at hd
    exact Nat.le_of_dvd (by decide) hd

/-- At most 1024 isomorphism classes have order 484. -/
theorem g_four_hundred_eighty_four_le : g 484 ≤ 1024 := by
  let : Fact (Nat.Prime 11) := ⟨Nat.prime_eleven⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply g_prime_sq_mul_prime_sq_le_of_sylow_aut (p := 11) (q := 2) (b := 16)
    (by decide) (by decide)
  · intro d hd hm
    have hle := Nat.le_of_dvd (by decide : 0 < 2 ^ 2) hd
    change d % 11 = 1 % 11 at hm
    omega
  · intro N hN S
    have hd := card_sylow_mulAut_prime_square_dvd Nat.prime_eleven hN S
    have hpart : (2 : ℕ) ^ ((11 ^ 2 - 1) * (11 ^ 2 - 11)).factorization 2 = 16 := by decide +kernel
    rw [hpart] at hd
    exact Nat.le_of_dvd (by decide) hd

/-- info: 'Erdos1160.g_four_hundred_forty_one_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_four_hundred_forty_one_le

/-- info: 'Erdos1160.g_four_hundred_eighty_four_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_four_hundred_eighty_four_le

end Erdos1160
