module

public import Erdos1160.PrimeSquareBinaryValuation
import Mathlib.FieldTheory.Finite.Basic

/-!
# Sylow two-subgroup orders in the three-dimensional general linear group
-/

@[expose] public section

namespace Erdos1160

local instance primeCubeBinaryValuationPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem card_gl_three_eq_card_gl_two_mul {p : ℕ} [Fact p.Prime] :
    Nat.card (Matrix.GeneralLinearGroup (Fin 3) (ZMod p)) =
      Nat.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod p)) * (p ^ 2 * (p ^ 3 - 1)) := by
  rw [Matrix.card_GL_field (𝔽 := ZMod p) 3, Matrix.card_GL_field (𝔽 := ZMod p) 2,
    ZMod.card, Fin.prod_univ_three, Fin.prod_univ_two]
  simp only [Fin.val_zero, Fin.val_one, show ((2 : Fin 3) : ℕ) = 2 from rfl, pow_zero, pow_one]
  have h₁ : p ^ 3 - p = p * (p ^ 2 - 1) := by rw [Nat.mul_sub, mul_one, ← pow_succ']
  have h₂ : p ^ 3 - p ^ 2 = p * (p ^ 2 - p) := by rw [Nat.mul_sub, ← pow_succ', ← pow_two]
  rw [h₁, h₂]
  ring

private theorem factorization_two_cube_sub_one {p : ℕ} (hp : 1 < p) (hodd : Odd p) :
    (p ^ 3 - 1).factorization 2 = (p - 1).factorization 2 := by
  have hfactor : p ^ 3 - 1 = (p - 1) * (p ^ 2 + p + 1) := by
    rw [Nat.sub_mul, one_mul]
    have hpoly : p * (p ^ 2 + p + 1) = p ^ 3 + (p ^ 2 + p) := by ring
    rw [hpoly]
    omega
  have hmod : p % 2 = 1 := by
    obtain ⟨j, hj⟩ := hodd
    omega
  have hres : (p ^ 2 + p + 1) % 2 = 1 := by
    rw [Nat.add_mod (p ^ 2 + p) 1, Nat.add_mod (p ^ 2) p, Nat.pow_mod, hmod]
  rw [hfactor, Nat.factorization_mul (by omega) (by positivity), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by omega : ¬ 2 ∣ p ^ 2 + p + 1), add_zero]

/-- A Sylow two-subgroup of the prime field units has order given by the two-part of
`p - 1`. -/
theorem card_sylow_two_zmod_units_eq {p : ℕ} [Fact p.Prime] (U : Sylow 2 (ZMod p)ˣ) :
    Nat.card U = 2 ^ (p - 1).factorization 2 := by
  rw [U.card_eq_multiplicity, Nat.card_eq_fintype_card, ZMod.card_units]

/-- In odd characteristic, the binary part of the three-dimensional linear group
order is the binary part in dimension two times the binary part of `p - 1`. -/
theorem card_sylow_two_gl_three_eq_card_gl_two_mul {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (S : Sylow 2 (Matrix.GeneralLinearGroup (Fin 3) (ZMod p)))
    (T : Sylow 2 (Matrix.GeneralLinearGroup (Fin 2) (ZMod p))) :
    Nat.card S = Nat.card T * 2 ^ (p - 1).factorization 2 := by
  have hp : p.Prime := Fact.out
  have hodd := hp.odd_of_ne_two hp2
  have hsq : p ^ 2 ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hcube : p ^ 3 - 1 ≠ 0 := Nat.sub_ne_zero_of_lt (Nat.one_lt_pow (by decide) hp.one_lt)
  rw [S.card_eq_multiplicity, T.card_eq_multiplicity, card_gl_three_eq_card_gl_two_mul,
    Nat.factorization_mul Nat.card_pos.ne' (mul_ne_zero hsq hcube), Finsupp.add_apply,
    Nat.factorization_mul hsq hcube, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (hodd.pow.not_two_dvd_nat : ¬ 2 ∣ p ^ 2),
    zero_add, factorization_two_cube_sub_one hp.one_lt hodd, pow_add]

/-- A plane Sylow two-subgroup and a Sylow two-subgroup of the field units
have the same product order as a three-dimensional Sylow two-subgroup. -/
theorem card_sylow_two_gl_three_eq_card_gl_two_mul_units {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (S : Sylow 2 (Matrix.GeneralLinearGroup (Fin 3) (ZMod p)))
    (T : Sylow 2 (Matrix.GeneralLinearGroup (Fin 2) (ZMod p))) (U : Sylow 2 (ZMod p)ˣ) :
    Nat.card S = Nat.card T * Nat.card U := by
  rw [card_sylow_two_zmod_units_eq, card_sylow_two_gl_three_eq_card_gl_two_mul hp2 S T]

/-- If `p` is one modulo four, the Sylow two-order is twice the cube of the
binary part of the base field units. -/
theorem card_sylow_two_gl_three_of_mod_four_eq_one {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    (S : Sylow 2 (Matrix.GeneralLinearGroup (Fin 3) (ZMod p))) :
    Nat.card S = 2 * (2 ^ (p - 1).factorization 2) ^ 3 := by
  let T : Sylow 2 (Matrix.GeneralLinearGroup (Fin 2) (ZMod p)) := Classical.choice inferInstance
  rw [card_sylow_two_gl_three_eq_card_gl_two_mul (by omega) S T,
    card_sylow_two_gl_two_of_mod_four_eq_one hp4 T, mul_assoc, ← pow_succ]

private theorem factorization_two_eq_one_of_residue_two {n : ℕ} (h : n % 4 = 2) :
    n.factorization 2 = 1 := by
  have hn : n = 2 * (n / 2) := by omega
  have hodd : ¬ 2 ∣ n / 2 := by omega
  nth_rw 1 [hn]
  rw [Nat.factorization_mul (by decide) (by omega), Finsupp.add_apply,
    Nat.prime_two.factorization_self, Nat.factorization_eq_zero_of_not_dvd hodd, add_zero]

/-- If `p` is three modulo four, the Sylow two-order is eight times the
binary part of `p + 1`. -/
theorem card_sylow_two_gl_three_of_mod_four_eq_three {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3)
    (S : Sylow 2 (Matrix.GeneralLinearGroup (Fin 3) (ZMod p))) :
    Nat.card S = 8 * 2 ^ (p + 1).factorization 2 := by
  have hp : p.Prime := Fact.out
  let T : Sylow 2 (Matrix.GeneralLinearGroup (Fin 2) (ZMod p)) := Classical.choice inferInstance
  have hminus := factorization_two_eq_one_of_residue_two (n := p - 1) (by omega)
  have hsq : p ^ 2 - 1 = (p - 1) * (p + 1) := by
    simpa only [one_pow, mul_comm] using (Nat.pow_two_sub_pow_two p 1)
  rw [card_sylow_two_gl_three_eq_card_gl_two_mul (by omega) S T,
    card_sylow_two_gl_two_of_mod_four_eq_three hp4 T, hsq,
    Nat.factorization_mul (by omega) (by positivity), Finsupp.add_apply, hminus, pow_add, pow_one]
  ring

/-- In any odd prime characteristic, the Sylow two-subgroup order in dimension
three is at most twice the cube of the field order. -/
theorem card_sylow_two_gl_three_le {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (S : Sylow 2 (Matrix.GeneralLinearGroup (Fin 3) (ZMod p))) :
    Nat.card S ≤ 2 * p ^ 3 := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  obtain ⟨j, hj⟩ := hp.odd_of_ne_two hp2
  have hmod : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hmod with hmod | hmod
  · rw [card_sylow_two_gl_three_of_mod_four_eq_one hmod S]
    have hp1 : p - 1 ≠ 0 := by omega
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ((Nat.ordProj_le 2 hp1).trans (Nat.sub_le _ _)) _)
  · rw [card_sylow_two_gl_three_of_mod_four_eq_three hmod S]
    have hsq : 8 ≤ p ^ 2 := (by decide : 8 ≤ 3 ^ 2).trans (Nat.pow_le_pow_left hp3 _)
    calc
      8 * 2 ^ (p + 1).factorization 2 ≤ 8 * (p + 1) :=
        Nat.mul_le_mul_left _ (Nat.ordProj_le 2 (by positivity))
      _ ≤ 8 * (2 * p) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * (p * 8) := by ring
      _ ≤ 2 * (p * p ^ 2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsq)
      _ = 2 * p ^ 3 := by ring

end Erdos1160

/-- info: 'Erdos1160.card_sylow_two_zmod_units_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_sylow_two_zmod_units_eq

/-- info: 'Erdos1160.card_sylow_two_gl_three_eq_card_gl_two_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_sylow_two_gl_three_eq_card_gl_two_mul

/-- info: 'Erdos1160.card_sylow_two_gl_three_eq_card_gl_two_mul_units' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_sylow_two_gl_three_eq_card_gl_two_mul_units

/-- info: 'Erdos1160.card_sylow_two_gl_three_of_mod_four_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_sylow_two_gl_three_of_mod_four_eq_one

/-- info: 'Erdos1160.card_sylow_two_gl_three_of_mod_four_eq_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_sylow_two_gl_three_of_mod_four_eq_three

/-- info: 'Erdos1160.card_sylow_two_gl_three_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_sylow_two_gl_three_le
