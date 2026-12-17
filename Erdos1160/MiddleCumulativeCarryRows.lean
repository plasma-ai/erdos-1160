module

public import Erdos1160.HigmanCount

/-!
# The cumulative carry budgets from exponent 25 to 28

The upper-half count, the restored previous power of two, and the earlier
excluded sum have separate allowances. These arithmetic checks combine them
using the exact spanning-family numerator and linear-group orders.
-/

@[expose] public section

open Finset

namespace Erdos1160

open Higman

/-- The Higman construction uses this quotient dimension for exponents 25 to 28. -/
def middleCarryDimension (m : ℕ) : ℕ := (2 * m - 1) / 3

/-- The complementary dimension in the Higman construction. -/
def middleCarryWidth (m : ℕ) : ℕ := m - middleCarryDimension m

/-- The number of quadratic coefficient positions. -/
def middleCarryPositionCount (m : ℕ) : ℕ :=
  middleCarryDimension m * (middleCarryDimension m + 1) / 2

/-- The exact numerator from spanning coefficient families. -/
def middleCarrySpanningProduct (m : ℕ) : ℕ :=
  ∏ i : Fin (middleCarryWidth m), (2 ^ middleCarryPositionCount m - 2 ^ i.val)

/-- The product of the two linear-group orders. -/
def middleCarryOrbitFactor (m : ℕ) : ℕ :=
  glCard (middleCarryDimension m) * glCard (middleCarryWidth m)

/-- The integer cap corresponding to a strict allowance of a fraction with denominator 128. -/
def middleCarryStrictCap (m a : ℕ) : ℕ :=
  (a * middleCarrySpanningProduct m - 1) / (128 * middleCarryOrbitFactor m)

/-- The upper-half fractions are `37/128`, `11/64`, `25/128` and `25/128`. -/
def middleCarryUpperHalfCap (m : ℕ) : ℕ :=
  middleCarryStrictCap m (if m = 25 then 37 else if m = 26 then 22 else 25)

/-- The restored dyadic count is charged to the odd-part-three subtotal.
Its separate fractions are `1/8`, `1/128`, `1/32` and `1/32`. -/
def middleCarryOddPartThreeCap (m : ℕ) : ℕ :=
  middleCarryStrictCap m (if m = 25 then 16 else if m = 26 then 1 else 4)

/-- The excluded sum begins with the exponent-24 upper bound. Its later
fractions are `27/64`, `3/16`, `15/64` and `15/64`. -/
def middleCarryExcludedCap (m : ℕ) : ℕ :=
  if m = 24 then 2 ^ 777
  else middleCarryStrictCap m (if m = 25 then 54 else if m = 26 then 24 else 30)

set_option exponentiation.threshold 2048 in
/-- The three upper budgets add to at most the stated excluded budget. -/
theorem middle_carry_caps_add_le : ∀ m < 29, 25 ≤ m →
    middleCarryExcludedCap (m - 1) + middleCarryOddPartThreeCap m + middleCarryUpperHalfCap m ≤
      middleCarryExcludedCap m := by
  decide +kernel

set_option exponentiation.threshold 2048 in
/-- The discarded quadratic families leave a gap larger than the excluded cap. -/
theorem middle_carry_caps_lt_spanning : ∀ m < 29, 25 ≤ m →
    middleCarryOrbitFactor m * middleCarryExcludedCap m +
      (2 ^ middleCarryDimension m - 1) *
        2 ^ (middleCarryWidth m * (middleCarryPositionCount m - middleCarryDimension m)) <
      middleCarrySpanningProduct m := by
  decide +kernel

set_option exponentiation.threshold 2048 in
/-- Starting with the exponent-24 excluded cap, an upper-half bound and a
bound for the restored term suffice at each of the next four exponents. -/
theorem middle_excluded_cap_of_carry {excluded restored upperHalf : ℕ → ℕ}
    (h24 : excluded 24 ≤ 2 ^ 777)
    (hstep : ∀ m, 25 ≤ m → m ≤ 28 →
      excluded m ≤ excluded (m - 1) + restored m + upperHalf m)
    (hrestored : ∀ m, 25 ≤ m → m ≤ 28 → restored m ≤ middleCarryOddPartThreeCap m)
    (hupperHalf : ∀ m, 25 ≤ m → m ≤ 28 → upperHalf m ≤ middleCarryUpperHalfCap m) :
    ∀ m, 24 ≤ m → m ≤ 28 → excluded m ≤ middleCarryExcludedCap m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro _
    simpa [middleCarryExcludedCap] using h24
  | succ m hm ih =>
    intro hm28
    have hn25 : 25 ≤ m + 1 := by omega
    have hprevious : excluded m ≤ middleCarryExcludedCap m := ih (by omega)
    calc
      _ ≤ excluded m + restored (m + 1) + upperHalf (m + 1) := by
        simpa only [Nat.add_sub_cancel] using hstep (m + 1) hn25 hm28
      _ ≤ middleCarryExcludedCap m + middleCarryOddPartThreeCap (m + 1) +
          middleCarryUpperHalfCap (m + 1) := Nat.add_le_add
            (Nat.add_le_add hprevious (hrestored _ hn25 hm28)) (hupperHalf _ hn25 hm28)
      _ ≤ _ := by
        simpa only [Nat.add_sub_cancel] using middle_carry_caps_add_le (m + 1) (by omega) hn25

end Erdos1160

/-- info: 'Erdos1160.middle_excluded_cap_of_carry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.middle_excluded_cap_of_carry
