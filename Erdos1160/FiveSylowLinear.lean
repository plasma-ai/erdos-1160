module

public import Mathlib.GroupTheory.Sylow
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Sylow 5-subgroups of binary general linear groups

Only the factors indexed by a multiple of four contribute to the
5-part of the binary general linear group order. Lifting the exponent
reduces their contribution to a factorial.
-/

@[expose] public section

open Finset

namespace Erdos1160

local instance fiveSylowLinearPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

private theorem five_dvd_two_pow_sub_one_iff (j : ℕ) : 5 ∣ 2 ^ j - 1 ↔ 4 ∣ j := by
  have hmod : (2 : ℕ) ^ j ≡ 2 ^ (j % 4) [MOD 5] := by
    have he : (2 : ℕ) ^ j = 2 ^ (j % 4) * (2 ^ 4) ^ (j / 4) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    rw [he]
    have h4 : (2 : ℕ) ^ 4 ≡ 1 [MOD 5] := by decide
    simpa only [one_pow, mul_one] using ((Nat.ModEq.refl ((2 : ℕ) ^ (j % 4))).mul
      (h4.pow (j / 4)))
  have hpos : 0 < (2 : ℕ) ^ j := pow_pos (by decide) _
  rw [← Nat.modEq_iff_dvd' hpos, Nat.ModEq.comm]
  change 2 ^ j % 5 = 1 % 5 ↔ 4 ∣ j
  rw [hmod, Nat.dvd_iff_mod_eq_zero]
  have hlt : j % 4 < 4 := Nat.mod_lt _ (by decide)
  generalize hk : j % 4 = r at hlt ⊢
  interval_cases r <;> decide

private theorem factorization_five_two_pow_mul_four (k : ℕ) (hk : k ≠ 0) :
    (2 ^ (4 * k) - 1).factorization 5 = 1 + k.factorization 5 := by
  rw [pow_mul]
  simp only [Nat.factorization_def _ Nat.prime_five]
  have hv := padicValNat.pow_sub_pow (p := 5) (x := 16) (y := 1)
    (by decide : Odd 5) (by decide) (by decide) (by decide) hk
  have h15 : padicValNat 5 (16 - 1) = 1 := by
    rw [← Nat.factorization_def _ Nat.prime_five]
    change (3 * 5).factorization 5 = 1
    rw [Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (show ¬ 5 ∣ (3 : ℕ) by decide),
      Nat.prime_five.factorization_self, zero_add]
  rw [show (2 : ℕ) ^ 4 = 16 by decide]
  simpa only [one_pow, h15] using hv

private theorem sum_factorization_five_two_pow_sub_one (d : ℕ) :
    (∑ j ∈ range d, (2 ^ (j + 1) - 1).factorization 5) =
      d / 4 + (d / 4).factorial.factorization 5 := by
  induction d with
  | zero => simp
  | succ d ih =>
      rw [sum_range_succ, ih]
      by_cases hd : 4 ∣ d + 1
      · have hmul : 4 * ((d + 1) / 4) = d + 1 := Nat.mul_div_cancel' hd
        have hne : (d + 1) / 4 ≠ 0 := by omega
        have hterm : (2 ^ (d + 1) - 1).factorization 5 =
            1 + ((d + 1) / 4).factorization 5 := by
          conv_lhs => rw [← hmul]
          exact factorization_five_two_pow_mul_four _ hne
        have hdiv : (d + 1) / 4 = d / 4 + 1 := by omega
        rw [hterm, hdiv, Nat.factorial_succ,
          Nat.factorization_mul (by omega) (Nat.factorial_ne_zero _), Finsupp.add_apply]
        omega
      · have hdiv : (d + 1) / 4 = d / 4 := by
          rw [Nat.dvd_iff_mod_eq_zero] at hd
          omega
        have hz := Nat.factorization_eq_zero_of_not_dvd
          (mt (five_dvd_two_pow_sub_one_iff (d + 1)).mp hd)
        rw [hz, add_zero, hdiv]

/-- The exact multiplicity of five in the order of the binary general
linear group. -/
theorem factorization_five_card_binary_generalLinearGroup (d : ℕ) :
    (Nat.card (Matrix.GeneralLinearGroup (Fin d) (ZMod 2))).factorization 5 =
      d / 4 + (d / 4).factorial.factorization 5 := by
  rw [Matrix.card_GL_field (𝔽 := ZMod 2) d, ZMod.card]
  classical
  have hd (i : Fin d) : (2 : ℕ) ^ (i : ℕ) < 2 ^ d :=
    (Nat.pow_lt_pow_iff_right (by decide)).mpr i.isLt
  rw [Nat.factorization_prod_apply (fun i _ => Nat.sub_ne_zero_of_lt (hd i))]
  have hf (i : Fin d) :
      (2 ^ d - 2 ^ (i : ℕ)).factorization 5 = (2 ^ (d - (i : ℕ)) - 1).factorization 5 := by
    have he : (2 : ℕ) ^ d = 2 ^ (i : ℕ) * 2 ^ (d - (i : ℕ)) := by
      rw [← pow_add, Nat.add_sub_of_le i.isLt.le]
    have hne : 2 ^ (d - (i : ℕ)) - 1 ≠ 0 := by
      apply Nat.sub_ne_zero_of_lt
      simpa only [pow_zero] using
        (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mpr
          (Nat.sub_pos_of_lt i.isLt)
    have hfactor : (2 : ℕ) ^ d - 2 ^ (i : ℕ) = 2 ^ (i : ℕ) * (2 ^ (d - (i : ℕ)) - 1) := by
      rw [he, Nat.mul_sub, mul_one]
    rw [hfactor, Nat.factorization_mul (pow_ne_zero _ (by decide)) hne, Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply,
      Nat.factorization_eq_zero_of_not_dvd (show ¬ 5 ∣ (2 : ℕ) by decide), nsmul_zero, zero_add]
  simp_rw [hf]
  rw [Finset.sum_fin_eq_sum_range]
  calc
    _ = ∑ i ∈ range d, (2 ^ (d - 1 - i + 1) - 1).factorization 5 := by
      apply sum_congr rfl
      intro i hi
      have hi' := mem_range.mp hi
      rw [dite_eq_left hi', show d - 1 - i + 1 = d - i by omega]
    _ = ∑ i ∈ range d, (2 ^ (i + 1) - 1).factorization 5 :=
      Finset.sum_range_reflect (fun i => (2 ^ (i + 1) - 1).factorization 5) d
    _ = _ := sum_factorization_five_two_pow_sub_one d

/-- A Sylow 5-subgroup of the binary general linear group has at most
`2 ^ (3 * (d / 4))` elements. -/
theorem card_sylow_five_binary_generalLinearGroup_le {d : ℕ}
    (P : Sylow 5 (Matrix.GeneralLinearGroup (Fin d) (ZMod 2))) :
    Nat.card P ≤ 2 ^ (3 * (d / 4)) := by
  rw [P.card_eq_multiplicity, factorization_five_card_binary_generalLinearGroup]
  let b := d / 4
  let v := b + b.factorial.factorization 5
  change 5 ^ v ≤ 2 ^ (3 * b)
  have hv : 4 * v ≤ 5 * b := by
    have hfac := Nat.sub_one_mul_factorization_factorial (n := b) Nat.prime_five
    dsimp [v]
    omega
  apply (Nat.pow_le_pow_iff_left (n := 5) (by decide)).mp
  calc
    ((5 : ℕ) ^ v) ^ 5 = (5 ^ 5) ^ v := by rw [← pow_mul, ← pow_mul, mul_comm v 5]
    _ ≤ (2 ^ 12) ^ v := Nat.pow_le_pow_left (by decide) _
    _ ≤ (2 ^ (3 * b)) ^ 5 := by
      rw [← pow_mul, ← pow_mul]
      apply Nat.pow_le_pow_right (by decide)
      omega

end Erdos1160

/-- info: 'Erdos1160.card_sylow_five_binary_generalLinearGroup_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_sylow_five_binary_generalLinearGroup_le
