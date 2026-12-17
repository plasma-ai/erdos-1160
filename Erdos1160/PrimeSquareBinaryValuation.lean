module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.Sylow
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# The Sylow two-subgroup order in the general linear group of a prime field plane
-/

@[expose] public section

namespace Erdos1160

local instance primeSquareBinaryValuationPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem factorization_two_eq_one_of_mod_four_eq_two {n : ℕ} (h : n % 4 = 2) :
    n.factorization 2 = 1 := by
  have hn : n ≠ 0 := by omega
  have htwo : 2 ∣ n := by omega
  have hfour : ¬ 2 ^ 2 ∣ n := by
    change ¬ 4 ∣ n
    omega
  have hlow := Nat.prime_two.factorization_pos_of_dvd hn htwo
  have hupp : ¬ 2 ≤ n.factorization 2 := fun hm =>
    hfour ((Nat.prime_two.pow_dvd_iff_le_factorization hn).mpr hm)
  omega

private theorem factorization_two_sq_sub_one {p : ℕ} (hp : 1 < p) :
    (p ^ 2 - 1).factorization 2 = (p - 1).factorization 2 + (p + 1).factorization 2 := by
  have h : p ^ 2 - 1 = (p - 1) * (p + 1) := by
    simpa only [one_pow, mul_comm] using (Nat.pow_two_sub_pow_two p 1)
  rw [h, Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply]

private theorem card_gl_two_zmod {p : ℕ} [Fact p.Prime] :
    Nat.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod p)) = (p ^ 2 - 1) * (p ^ 2 - p) := by
  rw [Matrix.card_GL_field (𝔽 := ZMod p), ZMod.card, Fin.prod_univ_two]
  simp

private theorem card_sylow_two_gl_two_eq {p : ℕ} [Fact p.Prime] (hodd : ¬ 2 ∣ p)
    (S : Sylow 2 (Matrix.GeneralLinearGroup (Fin 2) (ZMod p))) :
    Nat.card S = 2 ^ ((p ^ 2 - 1).factorization 2 + (p - 1).factorization 2) := by
  have hp : p.Prime := Fact.out
  have hp1 : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hp.one_lt
  have hsquare : p ^ 2 - 1 ≠ 0 := Nat.sub_ne_zero_of_lt (Nat.one_lt_pow (by decide) hp.one_lt)
  have hm : p ^ 2 - p = p * (p - 1) := by
    rw [pow_two, Nat.mul_sub_left_distrib, mul_one]
  rw [S.card_eq_multiplicity, card_gl_two_zmod, hm,
    Nat.factorization_mul hsquare (mul_ne_zero hp.ne_zero hp1), Finsupp.add_apply,
    Nat.factorization_mul hp.ne_zero hp1, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hodd, zero_add]

/-- In the split case, the Sylow two-subgroup has twice the square
of the two-part of the field unit group. -/
theorem card_sylow_two_gl_two_of_mod_four_eq_one {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1)
    (S : Sylow 2 (Matrix.GeneralLinearGroup (Fin 2) (ZMod p))) :
    Nat.card S = 2 * (2 ^ (p - 1).factorization 2) ^ 2 := by
  have hprime : p.Prime := Fact.out
  have hplus := factorization_two_eq_one_of_mod_four_eq_two (n := p + 1) (by omega)
  rw [card_sylow_two_gl_two_eq (by omega) S, factorization_two_sq_sub_one hprime.one_lt, hplus,
    ← pow_mul, show (p - 1).factorization 2 + 1 + (p - 1).factorization 2 =
      1 + (p - 1).factorization 2 * 2 by omega, pow_add, pow_one]

/-- In the nonsplit case, the Sylow two-subgroup has twice the two-part of the
unit group of the quadratic extension field. -/
theorem card_sylow_two_gl_two_of_mod_four_eq_three {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3)
    (S : Sylow 2 (Matrix.GeneralLinearGroup (Fin 2) (ZMod p))) :
    Nat.card S = 2 * 2 ^ (p ^ 2 - 1).factorization 2 := by
  have hminus := factorization_two_eq_one_of_mod_four_eq_two (n := p - 1) (by omega)
  rw [card_sylow_two_gl_two_eq (by omega) S, hminus, pow_add, pow_one, mul_comm]

/-- The split case is bounded by twice the square of the base field unit group order. -/
theorem card_sylow_two_gl_two_le_of_mod_four_eq_one {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1)
    (S : Sylow 2 (Matrix.GeneralLinearGroup (Fin 2) (ZMod p))) :
    Nat.card S ≤ 2 * (p - 1) ^ 2 := by
  have hprime : p.Prime := Fact.out
  rw [card_sylow_two_gl_two_of_mod_four_eq_one hp S]
  exact Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.ordProj_le 2 (Nat.sub_ne_zero_of_lt hprime.one_lt)) _)

/-- The nonsplit case is bounded by four times the sum of the field order and one. -/
theorem card_sylow_two_gl_two_le_of_mod_four_eq_three {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3)
    (S : Sylow 2 (Matrix.GeneralLinearGroup (Fin 2) (ZMod p))) :
    Nat.card S ≤ 4 * (p + 1) := by
  have hprime : p.Prime := Fact.out
  have hminus := factorization_two_eq_one_of_mod_four_eq_two (n := p - 1) (by omega)
  calc
    Nat.card S = 4 * 2 ^ (p + 1).factorization 2 := by
      rw [card_sylow_two_gl_two_of_mod_four_eq_three hp S, factorization_two_sq_sub_one hprime.one_lt,
        hminus, pow_add, pow_one, ← mul_assoc, show (2 : ℕ) * 2 = 4 from rfl]
    _ ≤ 4 * (p + 1) := Nat.mul_le_mul_left _ (Nat.ordProj_le 2 (by omega))

end Erdos1160

/-- info: 'Erdos1160.card_sylow_two_gl_two_of_mod_four_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_sylow_two_gl_two_of_mod_four_eq_one

/-- info: 'Erdos1160.card_sylow_two_gl_two_of_mod_four_eq_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_sylow_two_gl_two_of_mod_four_eq_three

/-- info: 'Erdos1160.card_sylow_two_gl_two_le_of_mod_four_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_sylow_two_gl_two_le_of_mod_four_eq_one

/-- info: 'Erdos1160.card_sylow_two_gl_two_le_of_mod_four_eq_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_sylow_two_gl_two_le_of_mod_four_eq_three
