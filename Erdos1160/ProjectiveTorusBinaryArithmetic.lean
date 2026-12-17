module

public import Erdos1160.OddParts
import Mathlib.Tactic.Linarith

/-!
# Binary parts of odd-characteristic projective linear group orders
-/

@[expose] public section

namespace Erdos1160

/-- Among the consecutive even numbers `q - 1` and `q + 1`, exactly one
contributes an odd factor after division by two. -/
theorem projective_linear_two_odd_order_parts_strengthened {q s : ℕ} (hq : 5 ≤ q) (ho : Odd q)
    (hs : s * 2 = q * (q ^ 2 - 1)) : ordProj[2] s ≤ q + 1 ∧ q * ((q - 1) / 2) ≤ oddPart s := by
  let k := q / 4
  have hmod : q = 4 * k + 1 ∨ q = 4 * k + 3 := by
    obtain ⟨j, hj⟩ := ho
    dsimp [k]
    omega
  have hfac : ∃ r : ℕ, 0 < r ∧ r ≤ q + 1 ∧ s = (q * (2 * k + 1)) * r := by
    have hsq : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ (by omega)
    have hsub := Nat.sub_add_cancel hsq
    rcases hmod with h | h
    · refine ⟨4 * k, by omega, by omega, ?_⟩
      rw [h] at hs hsub ⊢
      nlinarith only [hs, hsub, congrArg ((4 * k + 1) * ·) hsub]
    · refine ⟨4 * k + 4, by omega, by omega, ?_⟩
      rw [h] at hs hsub ⊢
      nlinarith only [hs, hsub, congrArg ((4 * k + 3) * ·) hsub]
  obtain ⟨r, hr, hrq, rfl⟩ := hfac
  have ht : Odd (2 * k + 1) := ⟨k, by omega⟩
  have hqt := ho.mul ht
  have hqt0 : q * (2 * k + 1) ≠ 0 := mul_ne_zero (by omega) (by omega)
  have hbin : ordProj[2] (q * (2 * k + 1)) = 1 := by
    rw [Nat.factorization_eq_zero_of_not_dvd hqt.not_two_dvd_nat, pow_zero]
  constructor
  · rw [Nat.ordProj_mul 2 hqt0 hr.ne', hbin, one_mul]
    exact (Nat.ordProj_le 2 hr.ne').trans hrq
  · have hdiv := Nat.dvd_ordCompl_of_dvd_not_dvd
      (dvd_mul_right (q * (2 * k + 1)) r) hqt.not_two_dvd_nat
    have hl := Nat.le_of_dvd (Nat.ordCompl_pos 2 (mul_ne_zero hqt0 hr.ne')) hdiv
    exact (Nat.mul_le_mul_left q (by omega : (q - 1) / 2 ≤ 2 * k + 1)).trans hl

/-- Two free split-torus orbits allow an outer group of order up to
`2 * ((q - 1) / 2) ^ 2` at each odd field size. -/
theorem projective_linear_two_binary_component_of_two_torus_bound {q s u : ℕ}
    (hq : 5 ≤ q) (ho : Odd q) (hs : s * 2 = q * (q ^ 2 - 1)) (hu : 0 < u)
    (hout : u ≤ 2 * ((q - 1) / 2) ^ 2) :
    2 * ordProj[2] s * ordProj[2] u ≤ oddPart s ^ 2 := by
  let m := (q - 1) / 2
  obtain ⟨hbin, hodd⟩ := projective_linear_two_odd_order_parts_strengthened hq ho hs
  have hbound := (Nat.ordProj_le 2 hu.ne').trans hout
  have hq2 : 4 * (q + 1) ≤ q ^ 2 := by nlinarith [Nat.mul_le_mul_right q hq]
  calc
    _ ≤ (2 * (q + 1)) * (2 * m ^ 2) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hbin) hbound
    _ = (4 * (q + 1)) * m ^ 2 := by ring
    _ ≤ q ^ 2 * m ^ 2 := Nat.mul_le_mul_right _ hq2
    _ = (q * m) ^ 2 := (mul_pow _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_left hodd 2

/-- One free split-torus orbit allows an outer group of order up to
`q - 1` at each even field size. -/
theorem projective_linear_two_binary_component_of_one_torus_bound {f s u : ℕ}
    (hf : 2 ≤ f) (hs : s = 2 ^ f * ((2 ^ f) ^ 2 - 1)) (hu : 0 < u)
    (hout : u ≤ 2 ^ f - 1) :
    2 * ordProj[2] s * ordProj[2] u ≤ oddPart s ^ 2 := by
  let q := 2 ^ f
  have hq : 4 ≤ q := Nat.pow_le_pow_right (by decide : 0 < 2) hf
  have hqeven : 2 ∣ q := dvd_pow_self 2 (by omega : f ≠ 0)
  have hq2even : 2 ∣ q ^ 2 := hqeven.trans (dvd_pow_self q (by decide : 2 ≠ 0))
  have hodd : ¬ 2 ∣ q ^ 2 - 1 := by
    have hpos : 0 < q ^ 2 := pow_pos (by omega) _
    omega
  change s = 2 ^ f * (q ^ 2 - 1) at hs
  have hparts := Nat.factorization_eq_zero_of_not_dvd hodd
  have hgt : 1 < q ^ 2 := one_lt_pow₀ (by omega) (by decide)
  have hrest : q ^ 2 - 1 ≠ 0 := by omega
  have hbin : ordProj[2] s = q := by
    change 2 ^ s.factorization 2 = 2 ^ f
    rw [hs, Nat.factorization_mul (pow_ne_zero _ (by decide)) hrest, Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two, hparts, add_zero]
  have hoddpart : oddPart s = q ^ 2 - 1 := by
    rw [hs, oddPart, Nat.ordCompl_pow_mul_of_not_dvd f Nat.prime_two hodd]
  have hsq : 2 * q ≤ q ^ 2 - 1 := by
    have h := Nat.mul_le_mul_right q hq
    have hpos : 0 < q ^ 2 := pow_pos (by omega) _
    nlinarith only [h, Nat.sub_add_cancel hpos]
  have hU : ordProj[2] u ≤ q ^ 2 - 1 := ((Nat.ordProj_le 2 hu.ne').trans hout).trans (by omega)
  rw [hbin, hoddpart, pow_two]
  exact Nat.mul_le_mul hsq hU

end Erdos1160

/-- info: 'Erdos1160.projective_linear_two_binary_component_of_two_torus_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.projective_linear_two_binary_component_of_two_torus_bound
