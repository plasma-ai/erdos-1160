module

public import Erdos1160.HigmanMiddleComparator
public import Erdos1160.OddParts

/-!
# The six solvable mixed-even budgets at exponents 29 to 32

The odd parts other than one and three belong to one of six families.
Their individual allowances from the finite proof fit within one part
in 128 of the ordinary Higman comparator.
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace Erdos1160

open Higman

private theorem other_solvable_le_six_families (m : ℕ) :
    (∑ n ∈ Ico 1 (2 ^ m) with Even n ∧ oddPart n ≠ 1 ∧ oddPart n ≠ 3,
      gWith (fun G => Group.IsSolvable G) n) ≤
      (∑ n ∈ Ico 1 (2 ^ m) with oddPart n ∈ ({5, 7, 11, 13} : Finset ℕ),
        gWith (fun G => Group.IsSolvable G) n) +
      (∑ n ∈ Ico 1 (2 ^ m) with oddPart n ∈ ({9, 15} : Finset ℕ),
        gWith (fun G => Group.IsSolvable G) n) +
      (∑ n ∈ Ico 1 (2 ^ m) with oddPart n ∈ ({17, 19, 21, 23, 29, 31} : Finset ℕ),
        gWith (fun G => Group.IsSolvable G) n) +
      (∑ n ∈ Ico 1 (2 ^ m) with oddPart n = 25, gWith (fun G => Group.IsSolvable G) n) +
      (∑ n ∈ Ico 1 (2 ^ m) with oddPart n = 27, gWith (fun G => Group.IsSolvable G) n) +
      ∑ n ∈ Ico 1 (2 ^ m) with 33 ≤ oddPart n, gWith (fun G => Group.IsSolvable G) n := by
  simp only [sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun n hn => ?_
  have hn0 : n ≠ 0 := Nat.ne_of_gt ((mem_Ico.mp hn).1)
  obtain ⟨j, hj⟩ := odd_oddPart hn0
  by_cases h : 33 ≤ oddPart n
  · by_cases he : Even n <;> simp [h, he, show oddPart n ≠ 1 by omega, show oddPart n ≠ 3 by omega]
  · have hj15 : j ≤ 15 := by omega
    rw [hj]
    interval_cases j <;> by_cases he : Even n <;> simp [he]

/-- The six cofactor estimates combine into the solvable input for the
upper-half cumulative comparison. -/
theorem other_solvable_budget_of_six_families (m : ℕ)
    (h5 : 2 ^ 8 * (middleHigmanDenominator m *
      (∑ n ∈ Ico 1 (2 ^ m) with oddPart n ∈ ({5, 7, 11, 13} : Finset ℕ),
        gWith (fun G => Group.IsSolvable G) n)) ≤ middleHigmanNumerator m)
    (h9 : 2 ^ 17 * (middleHigmanDenominator m *
      (∑ n ∈ Ico 1 (2 ^ m) with oddPart n ∈ ({9, 15} : Finset ℕ),
        gWith (fun G => Group.IsSolvable G) n)) ≤ middleHigmanNumerator m)
    (h17 : 2 ^ 10 * (middleHigmanDenominator m *
      (∑ n ∈ Ico 1 (2 ^ m) with oddPart n ∈ ({17, 19, 21, 23, 29, 31} : Finset ℕ),
        gWith (fun G => Group.IsSolvable G) n)) ≤ middleHigmanNumerator m)
    (h25 : 2 ^ 189 * (middleHigmanDenominator m *
      (∑ n ∈ Ico 1 (2 ^ m) with oddPart n = 25, gWith (fun G => Group.IsSolvable G) n)) ≤
      middleHigmanNumerator m)
    (h27 : 2 ^ 21 * (middleHigmanDenominator m *
      (∑ n ∈ Ico 1 (2 ^ m) with oddPart n = 27, gWith (fun G => Group.IsSolvable G) n)) ≤
      middleHigmanNumerator m)
    (h33 : 2 ^ 11 * (middleHigmanDenominator m *
      (∑ n ∈ Ico 1 (2 ^ m) with 33 ≤ oddPart n, gWith (fun G => Group.IsSolvable G) n)) ≤
      middleHigmanNumerator m) :
    128 * (middleHigmanDenominator m *
      (∑ n ∈ Ico 1 (2 ^ m) with Even n ∧ oddPart n ≠ 1 ∧ oddPart n ≠ 3,
        gWith (fun G => Group.IsSolvable G) n)) ≤ middleHigmanNumerator m := by
  have h := Nat.mul_le_mul_left (middleHigmanDenominator m) (other_solvable_le_six_families m)
  simp only [Nat.mul_add] at h
  have h25' := (Nat.mul_le_mul_right _ (by decide : 4096 ≤ (2 : ℕ) ^ 189)).trans h25
  simp only [show (2 : ℕ) ^ 8 = 256 by decide, show (2 : ℕ) ^ 17 = 131072 by decide,
    show (2 : ℕ) ^ 10 = 1024 by decide, show (2 : ℕ) ^ 21 = 2097152 by decide,
    show (2 : ℕ) ^ 11 = 2048 by decide] at h5 h9 h17 h27 h33
  omega

end Erdos1160

/-- info: 'Erdos1160.other_solvable_budget_of_six_families' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.other_solvable_budget_of_six_families
