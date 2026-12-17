module

public import Erdos1160.HigmanGaussianProduct
import Mathlib.Tactic.IntervalCases

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace Erdos1160.Higman

/-- Evaluate the Gaussian binomial coefficient using the independent-tuple product. -/
def gaussProduct (n m : ℕ) : ℕ :=
  if m ≤ n then (∏ i : Fin m, (2 ^ n - 2 ^ (i : ℕ))) / glCard m else 0

theorem gaussProduct_eq_gaussCard (n m : ℕ) : gaussProduct n m = gaussCard n m := by
  unfold gaussProduct
  split
  · exact (gaussCard_eq_product_div ‹_›).symm
  · exact (gaussCard_eq_zero_of_lt (lt_of_not_ge ‹_›)).symm

/-- Evaluate the class-two bound from the unrestricted Gaussian and spectral estimates. -/
def centralElementarySquareBoundEval (a : ℕ) : ℕ :=
  ∑ d ∈ Finset.range (a + 1),
    let k := a - d
    let D := d * (d + 1) / 2
    (gaussProduct D k + ∑ f : Fin d,
      let s := max f.val ((d - f.val) / 2)
      let strata := min (glCard d) (gaussProduct d f * (2 ^ (f * (d - f)) * glCard (d - f)))
      let kernels := min (gaussProduct D k) (2 ^ (k * (d * (s + 1) / 2)))
      strata * kernels) / glCard d

/-- Evaluate the best of the available Higman lower bounds at one exponent. -/
def higmanLowerBoundEval (m : ℕ) : ℕ :=
  (Finset.range (m + 1)).sup fun d =>
    let k := m - d
    let D := d * (d + 1) / 2
    (2 ^ (k * D) - 2 ^ k * 2 ^ ((k - 1) * D)) / (glCard d * glCard k)

theorem higmanLowerBoundEval_le (m : ℕ) : higmanLowerBoundEval m ≤ g (2 ^ m) := by
  classical
  unfold higmanLowerBoundEval
  apply Finset.sup_le
  intro d hd
  let k := m - d
  let D := d * (d + 1) / 2
  have hdk : d + k = m := Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hd))
  let : Finite (AddAut (Fin d → ZMod 2)) := finite_addAut d
  let : Finite (AddAut (Fin k → ZMod 2)) := finite_addAut k
  have hdpos : 0 < glCard d := (card_addAut_eq_glCard d) ▸ Nat.card_pos
  have hkpos : 0 < glCard k := (card_addAut_eq_glCard k) ▸ Nat.card_pos
  have h := higman_count_exact d k
  rw [hdk] at h
  have hsub : 2 ^ (k * D) - 2 ^ k * 2 ^ ((k - 1) * D) ≤ glCard d * glCard k * g (2 ^ m) :=
    Nat.sub_le_iff_le_add.mpr h
  change (2 ^ (k * D) - 2 ^ k * 2 ^ ((k - 1) * D)) / (glCard d * glCard k) ≤ _
  calc
    _ ≤ (glCard d * glCard k * g (2 ^ m)) / (glCard d * glCard k) := Nat.div_le_div_right hsub
    _ = _ := by rw [Nat.mul_comm, Nat.mul_div_cancel _ (Nat.mul_pos hdpos hkpos)]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 0 in
/-- The integer comparison for the first five exponents in the class-two range. -/
theorem weighted_classTwo_eval_lt_higman_small (a : ℕ) (ha : 8 ≤ a) (hA : a ≤ 12) :
    2 ^ a * centralElementarySquareBoundEval a < higmanLowerBoundEval (a + 2) := by
  interval_cases a <;> decide +kernel

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.weighted_classTwo_eval_lt_higman_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.weighted_classTwo_eval_lt_higman_small
