module

public import Erdos1160.PrimeSquareBinaryValuation
import all Erdos1160.PrimeCubeBinaryValuation

/-!
# Sylow two-subgroup orders in the four-dimensional general linear group

In odd characteristic the quotient of the dimension-four group order by
the square of the dimension-two group order has two-part exactly two.
-/

@[expose] public section

namespace Erdos1160

local instance primeFourthBinaryValuationPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

variable {p : ℕ} [Fact p.Prime]

local notation "GL₂" => Matrix.GeneralLinearGroup (Fin 2) (ZMod p)
local notation "GL₄" => Matrix.GeneralLinearGroup (Fin 4) (ZMod p)

private theorem card_gl_four_eq_card_gl_two_sq_mul :
    Nat.card GL₄ = Nat.card GL₂ ^ 2 * (p ^ 4 * (p ^ 2 + 1) * (p ^ 2 + p + 1)) := by
  rw [Matrix.card_GL_field (𝔽 := ZMod p) 4, Matrix.card_GL_field (𝔽 := ZMod p) 2,
    ZMod.card, Fin.prod_univ_four, Fin.prod_univ_two]
  simp only [Fin.val_zero, Fin.val_one, show ((2 : Fin 4) : ℕ) = 2 from rfl,
    show ((3 : Fin 4) : ℕ) = 3 from rfl, pow_zero, pow_one]
  have h₁ : p ^ 4 - p = p * (p ^ 3 - 1) := by rw [Nat.mul_sub, mul_one, ← pow_succ']
  have h₂ : p ^ 4 - p ^ 2 = p ^ 2 * (p ^ 2 - 1) := by rw [Nat.mul_sub, mul_one, ← pow_add]
  have h₃ : p ^ 4 - p ^ 3 = p ^ 3 * (p - 1) := by rw [Nat.mul_sub, mul_one, ← pow_succ]
  have h₄ : p ^ 4 - 1 = (p ^ 2 - 1) * (p ^ 2 + 1) := by
    rw [show p ^ 4 = (p ^ 2) ^ 2 by rw [← pow_mul]]
    simpa only [one_pow, mul_comm] using (Nat.pow_two_sub_pow_two (p ^ 2) 1)
  have h₅ : p ^ 3 - 1 = (p - 1) * (p ^ 2 + p + 1) := by
    rw [Nat.sub_mul, one_mul]
    have hpoly : p * (p ^ 2 + p + 1) = p ^ 3 + (p ^ 2 + p) := by ring
    rw [hpoly]
    omega
  have h₆ : p ^ 2 - p = p * (p - 1) := by rw [pow_two, Nat.mul_sub_left_distrib, mul_one]
  rw [h₁, h₂, h₃, h₄, h₅, h₆]
  ring

omit [Fact p.Prime] in
private theorem factorization_two_four_ratio (hp0 : p ≠ 0) (hodd : Odd p) :
    (p ^ 4 * (p ^ 2 + 1) * (p ^ 2 + p + 1)).factorization 2 = 1 := by
  have hmod : p % 2 = 1 := by
    obtain ⟨k, hk⟩ := hodd
    omega
  have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  have hplus : (p ^ 2 + 1) % 4 = 2 := by
    rw [Nat.add_mod, Nat.pow_mod]
    rcases hmod4 with hmod4 | hmod4 <;> rw [hmod4]
  have hlast : (p ^ 2 + p + 1) % 2 = 1 := by
    rw [Nat.add_mod (p ^ 2 + p) 1, Nat.add_mod (p ^ 2) p, Nat.pow_mod, hmod]
  have hpow : p ^ 4 ≠ 0 := pow_ne_zero _ hp0
  rw [Nat.factorization_mul (mul_ne_zero hpow (by positivity)) (by positivity), Finsupp.add_apply,
    Nat.factorization_mul hpow (by positivity), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (hodd.pow.not_two_dvd_nat : ¬ 2 ∣ p ^ 4),
    factorization_two_eq_one_of_residue_two hplus,
    Nat.factorization_eq_zero_of_not_dvd (by omega : ¬ 2 ∣ p ^ 2 + p + 1), zero_add, add_zero]

/-- The Sylow two-order in dimension four is twice the square of the
Sylow two-order in dimension two. -/
theorem card_sylow_two_gl_four_eq_twice_sq_gl_two (hp2 : p ≠ 2)
    (S : Sylow 2 GL₄) (T : Sylow 2 GL₂) :
    Nat.card S = 2 * Nat.card T ^ 2 := by
  have hp : p.Prime := Fact.out
  have hgl : Nat.card GL₂ ≠ 0 := Nat.card_pos.ne'
  have hratio : p ^ 4 * (p ^ 2 + 1) * (p ^ 2 + p + 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ hp.ne_zero) (by positivity)) (by positivity)
  have hval : (Nat.card GL₄).factorization 2 =
      (Nat.card GL₂).factorization 2 + (Nat.card GL₂).factorization 2 + 1 := by
    rw [card_gl_four_eq_card_gl_two_sq_mul, pow_two (Nat.card GL₂),
      Nat.factorization_mul (mul_ne_zero hgl hgl) hratio, Finsupp.add_apply,
      Nat.factorization_mul hgl hgl, Finsupp.add_apply,
      factorization_two_four_ratio hp.ne_zero (hp.odd_of_ne_two hp2)]
  rw [S.card_eq_multiplicity, T.card_eq_multiplicity, hval, pow_add, pow_one, pow_add, pow_two]
  ac_rfl

/-- In the split case, the Sylow two-order is eight times the fourth power
of the two-part of the base field units. -/
theorem card_sylow_two_gl_four_of_mod_four_eq_one (hp4 : p % 4 = 1) (S : Sylow 2 GL₄) :
    Nat.card S = 8 * (2 ^ (p - 1).factorization 2) ^ 4 := by
  let T : Sylow 2 GL₂ := Classical.choice inferInstance
  rw [card_sylow_two_gl_four_eq_twice_sq_gl_two (by omega) S T,
    card_sylow_two_gl_two_of_mod_four_eq_one hp4 T]
  ring

/-- In the nonsplit case, the Sylow two-order is thirty-two times the square
of the two-part of `p + 1`. -/
theorem card_sylow_two_gl_four_of_mod_four_eq_three (hp4 : p % 4 = 3) (S : Sylow 2 GL₄) :
    Nat.card S = 32 * (2 ^ (p + 1).factorization 2) ^ 2 := by
  let T : Sylow 2 GL₂ := Classical.choice inferInstance
  have hminus := factorization_two_eq_one_of_residue_two (n := p - 1) (by omega)
  have hsq : p ^ 2 - 1 = (p - 1) * (p + 1) := by
    simpa only [one_pow, mul_comm] using (Nat.pow_two_sub_pow_two p 1)
  rw [card_sylow_two_gl_four_eq_twice_sq_gl_two (by omega) S T,
    card_sylow_two_gl_two_of_mod_four_eq_three hp4 T, hsq,
    Nat.factorization_mul (by omega) (by positivity), Finsupp.add_apply, hminus, pow_add, pow_one]
  ring

/-- The split Sylow two-order is bounded by eight times the fourth power
of the order of the base field units. -/
theorem card_sylow_two_gl_four_le_of_mod_four_eq_one (hp4 : p % 4 = 1) (S : Sylow 2 GL₄) :
    Nat.card S ≤ 8 * (p - 1) ^ 4 := by
  have hp : p.Prime := Fact.out
  rw [card_sylow_two_gl_four_of_mod_four_eq_one hp4 S]
  exact Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.ordProj_le 2 (Nat.sub_ne_zero_of_lt hp.one_lt)) _)

/-- The nonsplit Sylow two-order is bounded by thirty-two times the square
of `p + 1`. -/
theorem card_sylow_two_gl_four_le_of_mod_four_eq_three (hp4 : p % 4 = 3) (S : Sylow 2 GL₄) :
    Nat.card S ≤ 32 * (p + 1) ^ 2 := by
  rw [card_sylow_two_gl_four_of_mod_four_eq_three hp4 S]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.ordProj_le 2 (by positivity)) _)

/-- For a prime at least five, the Sylow two-order in dimension four is
bounded by eight times the fourth power of the order of the base field units. -/
theorem card_sylow_two_gl_four_le (hp5 : 5 ≤ p) (S : Sylow 2 GL₄) :
    Nat.card S ≤ 8 * (p - 1) ^ 4 := by
  have hp : p.Prime := Fact.out
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
  have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hmod4 with hmod4 | hmod4
  · exact card_sylow_two_gl_four_le_of_mod_four_eq_one hmod4 S
  · have hquad : 2 * (p + 1) ≤ (p - 1) ^ 2 := calc
      _ ≤ 4 * (p - 1) := by omega
      _ ≤ _ := by
        rw [pow_two]
        exact Nat.mul_le_mul_right _ (by omega)
    calc
      _ ≤ 32 * (p + 1) ^ 2 := card_sylow_two_gl_four_le_of_mod_four_eq_three hmod4 S
      _ = 8 * (2 * (p + 1)) ^ 2 := by ring
      _ ≤ 8 * ((p - 1) ^ 2) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hquad _)
      _ = _ := by rw [← pow_mul]

end Erdos1160

/-- info: 'Erdos1160.card_sylow_two_gl_four_eq_twice_sq_gl_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_sylow_two_gl_four_eq_twice_sq_gl_two

/-- info: 'Erdos1160.card_sylow_two_gl_four_of_mod_four_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_sylow_two_gl_four_of_mod_four_eq_one

/-- info: 'Erdos1160.card_sylow_two_gl_four_of_mod_four_eq_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_sylow_two_gl_four_of_mod_four_eq_three

/-- info: 'Erdos1160.card_sylow_two_gl_four_le_of_mod_four_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_sylow_two_gl_four_le_of_mod_four_eq_one

/-- info: 'Erdos1160.card_sylow_two_gl_four_le_of_mod_four_eq_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_sylow_two_gl_four_le_of_mod_four_eq_three

/-- info: 'Erdos1160.card_sylow_two_gl_four_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_sylow_two_gl_four_le
