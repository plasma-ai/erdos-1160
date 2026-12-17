module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# A count of cube-one matrices over the ternary field
-/

@[expose] public section

open Finset

namespace Erdos1160

private abbrev TernaryMatrix := Matrix (Fin 3) (Fin 3) (ZMod 3)
private abbrev OtherEntries := Fin 7 → ZMod 3

private def admittedEntries (a : ZMod 3) (v : OtherEntries) : Prop :=
  let b := v 0
  let c := v 1
  let d := v 2
  let e := v 3
  let f := v 4
  let g := v 5
  let h := v 6
  let i := -a - e
  a ^ 2 + e ^ 2 + i ^ 2 + 2 * (b * d + c * g + f * h) = 0 ∧
    a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g) = 1

private instance (a : ZMod 3) (v : OtherEntries) : Decidable (admittedEntries a v) := by
  unfold admittedEntries
  infer_instance

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem admitted_entry_count (a : ZMod 3) :
    Nat.card {v : OtherEntries // admittedEntries a v} ≤ if a = 1 then 297 else 216 := by
  rw [Nat.card_eq_fintype_card]
  fin_cases a <;> decide +kernel

private theorem trace_eq_zero_of_ternary_cube_one {A : TernaryMatrix} (hA : A ^ 3 = 1) :
    A.trace = 0 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h3 : (3 : TernaryMatrix) = 0 := by decide +kernel
  have hnil : IsNilpotent (A - 1) := ⟨3, by
    calc
      (A - 1) ^ 3 = A ^ 3 - 3 * A ^ 2 + 3 * A - 1 := by noncomm_ring
      _ = 0 := by rw [h3, hA]; simp⟩
  have htrace := (Matrix.isNilpotent_trace_of_isNilpotent hnil).eq_zero
  rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin] at htrace
  simpa only [ZMod.natCast_self, sub_zero] using htrace

private theorem trace_square_fin_three (A : TernaryMatrix) :
    (A ^ 2).trace = A 0 0 ^ 2 + A 1 1 ^ 2 + A 2 2 ^ 2 +
      2 * (A 0 1 * A 1 0 + A 0 2 * A 2 0 + A 1 2 * A 2 1) := by
  rw [pow_two, Matrix.trace_fin_three]
  simp only [Matrix.mul_apply, Fin.sum_univ_three]
  ring

/-- A cube-one matrix has two vanishing traces and determinant one.
There are at most 729 matrices with these three conditions. -/
theorem card_ternary_three_cube_one_matrices_le :
    Nat.card {A : Matrix (Fin 3) (Fin 3) (ZMod 3) // A ^ 3 = 1} ≤ 729 := by
  let value (A : TernaryMatrix) : OtherEntries :=
    ![A 0 1, A 0 2, A 1 0, A 1 1, A 1 2, A 2 0, A 2 1]
  have hdiagonal (A : {A : TernaryMatrix // A ^ 3 = 1}) :
      A.val 2 2 = -A.val 0 0 - A.val 1 1 := by
    have h := trace_eq_zero_of_ternary_cube_one A.property
    rw [Matrix.trace_fin_three] at h
    linear_combination h
  let encode (A : {A : TernaryMatrix // A ^ 3 = 1}) :
      Σ a : ZMod 3, {v : OtherEntries // admittedEntries a v} := by
    refine ⟨A.val 0 0, value A.val, ?_⟩
    have hAA : (A.val ^ 2) ^ 3 = 1 := by
      rw [← pow_mul, show 2 * 3 = 3 * 2 by decide, pow_mul, A.property, one_pow]
    have htrace := trace_eq_zero_of_ternary_cube_one hAA
    rw [trace_square_fin_three, hdiagonal A] at htrace
    have hdet : A.val.det ^ 3 = 1 := by rw [← Matrix.det_pow, A.property, Matrix.det_one]
    have hdet' : A.val.det = 1 := (by decide +kernel : ∀ x : ZMod 3, x ^ 3 = 1 → x = 1) _ hdet
    rw [Matrix.det_fin_three, hdiagonal A] at hdet'
    refine ⟨htrace, ?_⟩
    change A.val 0 0 * (A.val 1 1 * (-A.val 0 0 - A.val 1 1) - A.val 1 2 * A.val 2 1) -
      A.val 0 1 * (A.val 1 0 * (-A.val 0 0 - A.val 1 1) - A.val 1 2 * A.val 2 0) +
      A.val 0 2 * (A.val 1 0 * A.val 2 1 - A.val 1 1 * A.val 2 0) = 1
    linear_combination hdet'
  have hinj : Function.Injective encode := by
    intro A B h
    have hfirst := congrArg Sigma.fst h
    have hrest := congrArg (fun x : Σ a : ZMod 3, {v : OtherEntries // admittedEntries a v} => x.2.val) h
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j
    · exact hfirst
    · exact congrFun hrest 0
    · exact congrFun hrest 1
    · exact congrFun hrest 2
    · exact congrFun hrest 3
    · exact congrFun hrest 4
    · exact congrFun hrest 5
    · exact congrFun hrest 6
    · change A.val 2 2 = B.val 2 2
      rw [hdiagonal A, hdiagonal B, show A.val 0 0 = B.val 0 0 from hfirst,
        show A.val 1 1 = B.val 1 1 from congrFun hrest 3]
  calc
    _ ≤ Nat.card (Σ a : ZMod 3, {v : OtherEntries // admittedEntries a v}) :=
      Nat.card_le_card_of_injective encode hinj
    _ = ∑ a : ZMod 3, Nat.card {v : OtherEntries // admittedEntries a v} := Nat.card_sigma
    _ ≤ ∑ a : ZMod 3, if a = 1 then 297 else 216 := sum_le_sum fun a _ => admitted_entry_count a
    _ = 729 := by decide +kernel

end Erdos1160

/--
info: 'Erdos1160.card_ternary_three_cube_one_matrices_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_ternary_three_cube_one_matrices_le
