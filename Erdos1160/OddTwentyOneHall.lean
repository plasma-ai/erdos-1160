module

public import Erdos1160.TwoPrimeOddHall

/-!
# Hall subgroups and Sylow seven normalizers at odd part twenty-one
-/

@[expose] public section

namespace Erdos1160

local instance oddTwentyOneHallPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
local instance oddTwentyOneHallPrimeSeven : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

variable {G : Type*} [Group G] [Finite G]

private theorem no_mixed_sylow_seven_count_at_twenty_one (j : ℕ) :
    (3 * 2 ^ j) % 7 ≠ 1 :=
  mul_two_pow_mod_ne_one_of_pow (m := 3) (by decide) (by decide) (by decide) j

/-- At odd part twenty-one the number of Sylow seven subgroups is a
power of eight, bounded by the available binary part. -/
theorem card_sylow_seven_eq_eight_pow_of_card_two_pow_mul_twenty_one
    {u : ℕ} (hG : Nat.card G = 2 ^ u * 21) :
    ∃ j : ℕ, 3 * j ≤ u ∧ Nat.card (Sylow 7 G) = 8 ^ j := by
  obtain ⟨v, hv, hcount⟩ := card_sylow_eq_two_pow_of_card_two_pow_mul_prime_mul_prime
    (p := 3) (q := 7) (by decide) (by decide) no_mixed_sylow_seven_count_at_twenty_one hG
  have hmod : (Nat.card (Sylow 7 G) : ZMod 7) = 1 := by
    rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
    exact card_sylow_modEq_one 7 G
  have hpow : (2 : ZMod 7) ^ v = 1 := by
    simpa only [hcount, Nat.cast_pow, Nat.cast_ofNat] using hmod
  have htwo : orderOf (2 : ZMod 7) = 3 := orderOf_eq_prime
    (by decide : (2 : ZMod 7) ^ 3 = 1) (by decide : (2 : ZMod 7) ≠ 1)
  have hdv : 3 ∣ v := htwo ▸ orderOf_dvd_of_pow_eq_one hpow
  obtain ⟨j, rfl⟩ := hdv
  exact ⟨j, hv, hcount.trans (pow_mul (2 : ℕ) 3 j)⟩

/-- The normalizer of a Sylow seven subgroup retains the full odd part
twenty-one and loses a multiple of three from the binary exponent. -/
theorem exists_card_normalizer_sylow_seven_of_card_two_pow_mul_twenty_one
    {u : ℕ} (P : Sylow 7 G) (hG : Nat.card G = 2 ^ u * 21) :
    ∃ j : ℕ, 3 * j ≤ u ∧ Nat.card (Sylow 7 G) = 8 ^ j ∧
      Nat.card (Subgroup.normalizer (P : Set G)) = 2 ^ (u - 3 * j) * 21 := by
  obtain ⟨j, hj, hcount⟩ := card_sylow_seven_eq_eight_pow_of_card_two_pow_mul_twenty_one hG
  let M := Subgroup.normalizer (P : Set G)
  have hidx : M.index = 2 ^ (3 * j) :=
    P.card_eq_index_normalizer.symm.trans (hcount.trans (pow_mul (2 : ℕ) 3 j).symm)
  have hmul := M.card_mul_index
  rw [hidx, hG] at hmul
  have hprod : (2 ^ (u - 3 * j) * 21) * 2 ^ (3 * j) = 2 ^ u * 21 := by
    rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel hj]
  exact ⟨j, hj, hcount, Nat.eq_of_mul_eq_mul_right (pow_pos (by decide : 0 < 2) _)
    (hmul.trans hprod.symm)⟩

/-- The normalizer of a Sylow seven subgroup contains a subgroup of order
twenty-one containing that Sylow subgroup. -/
theorem exists_subgroup_card_twenty_one_le_normalizer_of_card_two_pow_mul_twenty_one
    {u : ℕ} (P : Sylow 7 G) (hG : Nat.card G = 2 ^ u * 21) :
    ∃ H : Subgroup G, Nat.card H = 21 ∧ P.toSubgroup ≤ H ∧
      H ≤ Subgroup.normalizer (P : Set G) :=
  exists_subgroup_card_prime_mul_prime_le_normalizer_of_card_two_pow_mul_prime_mul_prime
    (p := 3) (q := 7) (by decide) (by decide) no_mixed_sylow_seven_count_at_twenty_one P hG

/-- Every group at odd part twenty-one has a subgroup of order twenty-one. -/
theorem exists_subgroup_card_twenty_one_of_card_two_pow_mul_twenty_one
    {u : ℕ} (hG : Nat.card G = 2 ^ u * 21) : ∃ H : Subgroup G, Nat.card H = 21 :=
  exists_subgroup_card_prime_mul_prime_of_card_two_pow_mul_prime_mul_prime
    (p := 3) (q := 7) (by decide) (by decide) no_mixed_sylow_seven_count_at_twenty_one hG

end Erdos1160

/-- info: 'Erdos1160.card_sylow_seven_eq_eight_pow_of_card_two_pow_mul_twenty_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_sylow_seven_eq_eight_pow_of_card_two_pow_mul_twenty_one

/-- info: 'Erdos1160.exists_card_normalizer_sylow_seven_of_card_two_pow_mul_twenty_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_card_normalizer_sylow_seven_of_card_two_pow_mul_twenty_one

/-- info: 'Erdos1160.exists_subgroup_card_twenty_one_le_normalizer_of_card_two_pow_mul_twenty_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_subgroup_card_twenty_one_le_normalizer_of_card_two_pow_mul_twenty_one

/-- info: 'Erdos1160.exists_subgroup_card_twenty_one_of_card_two_pow_mul_twenty_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_subgroup_card_twenty_one_of_card_two_pow_mul_twenty_one
