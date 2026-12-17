module

public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.List.Nodup

/-!
# Linear operations on packed binary assignments

A binary assignment is a sum of its one-bit assignments. Evaluating
selected columns by exclusive-or preserves this sum.
-/

@[expose] public section

namespace Erdos1160

/-- Evaluate the given columns on the first `d` bits of a binary assignment. -/
def binaryAssignment (d : ℕ) (column : ℕ → ℕ) (assignment : ℕ) : ℕ :=
  (List.range d).foldl (fun v j => if assignment.testBit j then v ^^^ column j else v) 0

private theorem foldl_binary_assignment (column : ℕ → ℕ) (assignment : ℕ) (L : List ℕ) (start : ℕ) :
    L.foldl (fun v j => if assignment.testBit j then v ^^^ column j else v) start =
      start ^^^ L.foldr (fun j v => (if assignment.testBit j then column j else 0) ^^^ v) 0 := by
  induction L generalizing start with
  | nil => simp
  | cons j L ih =>
      rw [List.foldl_cons, List.foldr_cons, ih]
      cases assignment.testBit j <;> simp [Nat.xor_assoc]

private theorem foldr_binary_assignment_xor (column : ℕ → ℕ) (L : List ℕ) (a b : ℕ) :
    L.foldr (fun j v => (if (a ^^^ b).testBit j then column j else 0) ^^^ v) 0 =
      L.foldr (fun j v => (if a.testBit j then column j else 0) ^^^ v) 0 ^^^
        L.foldr (fun j v => (if b.testBit j then column j else 0) ^^^ v) 0 := by
  induction L with
  | nil => simp
  | cons j L ih =>
      simp only [List.foldr_cons]
      rw [ih, Nat.testBit_xor]
      cases a.testBit j <;> cases b.testBit j <;> simp
      all_goals
        first
        | ac_rfl
        | symm
          calc
            _ = (column j ^^^ column j) ^^^
                (L.foldr (fun j v => (if a.testBit j then column j else 0) ^^^ v) 0 ^^^
                  L.foldr (fun j v => (if b.testBit j then column j else 0) ^^^ v) 0) := by ac_rfl
            _ = _ := by rw [Nat.xor_self, Nat.zero_xor]

/-- Column evaluation respects addition of binary assignments. -/
theorem binaryAssignment_xor (d : ℕ) (column : ℕ → ℕ) (a b : ℕ) :
    binaryAssignment d column (a ^^^ b) =
      binaryAssignment d column a ^^^ binaryAssignment d column b := by
  simp only [binaryAssignment, foldl_binary_assignment, Nat.zero_xor, foldr_binary_assignment_xor]

@[simp]
theorem binaryAssignment_zero (d : ℕ) (column : ℕ → ℕ) : binaryAssignment d column 0 = 0 := by
  simp [binaryAssignment]

private theorem binaryAssignment_foldr_single (column : ℕ → ℕ) (L : List ℕ) (hL : L.Nodup) (j : ℕ) :
    L.foldr (fun k v => (if k = j then column k else 0) ^^^ v) 0 = if j ∈ L then column j else 0 := by
  induction L with
  | nil => simp
  | cons k L ih =>
      obtain ⟨hn, hd⟩ := List.nodup_cons.mp hL
      by_cases h : k = j
      · subst k
        simp [ih hd, hn]
      · simp [ih hd, h, Ne.symm h]

/-- A one-bit assignment evaluates to its column. -/
theorem binaryAssignment_two_pow (d : ℕ) (column : ℕ → ℕ) {j : ℕ} (hj : j < d) :
    binaryAssignment d column (2 ^ j) = column j := by
  rw [binaryAssignment, foldl_binary_assignment, Nat.zero_xor]
  simp only [Nat.testBit_two_pow, decide_eq_true_eq]
  simp_rw [eq_comm (a := j)]
  rw [binaryAssignment_foldr_single _ _ List.nodup_range]
  simp [List.mem_range, hj]

private theorem xor_two_pow_of_lt {j a : ℕ} (h : a < 2 ^ j) : 2 ^ j ^^^ a = 2 ^ j + a := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [Nat.testBit_xor]
  rcases lt_trichotomy b j with hb | rfl | hb
  · rw [Nat.testBit_two_pow_of_ne (Ne.symm (ne_of_lt hb)), Nat.testBit_two_pow_add_gt hb]
    simp
  · simp [Nat.testBit_two_pow_self, Nat.testBit_two_pow_add_eq]
  · have hlarge : 2 ^ j + a < 2 ^ (j + 1) := by rw [pow_succ]; omega
    have hp : 2 ^ (j + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_two_pow_of_ne (ne_of_lt hb), Nat.testBit_lt_two_pow (lt_of_lt_of_le h
      (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt hb))), Nat.testBit_lt_two_pow (lt_of_lt_of_le hlarge hp)]
    decide

/-- A property closed under binary addition holds on every bounded assignment
if it holds on zero and all of the available one-bit assignments. -/
theorem binaryAssignment_induction {P : ℕ → Prop} (d : ℕ) (hzero : P 0)
    (hxor : ∀ a b, P a → P b → P (a ^^^ b)) (hone : ∀ j < d, P (2 ^ j))
    (assignment : ℕ) (hbound : assignment < 2 ^ d) : P assignment := by
  induction d generalizing assignment with
  | zero =>
      have h : assignment = 0 := by simpa using hbound
      exact h ▸ hzero
  | succ d ih =>
      have hsingle : ∀ j < d, P (2 ^ j) := fun j hj => hone j (Nat.lt_succ_of_lt hj)
      by_cases h : assignment < 2 ^ d
      · exact ih hsingle assignment h
      · let a := assignment - 2 ^ d
        have hsum : 2 ^ d + a = assignment := by dsimp [a]; omega
        have ha : a < 2 ^ d := by rw [pow_succ] at hbound; omega
        rw [← hsum, ← xor_two_pow_of_lt ha]
        exact hxor _ _ (hone d (Nat.lt_succ_self d)) (ih hsingle a ha)

end Erdos1160
