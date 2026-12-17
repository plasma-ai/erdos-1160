module

public import Erdos1160.HigmanCount

/-!
# Exact integer certificates for the middle cumulative comparisons

The row records the two dimensions in the disjoint Higman construction
and the upper bound on the cumulative sum after omitting the largest
smaller power of two. The kernel checks the comparison against the
spanning-family product, including the allowance for discarded maps.
-/

@[expose] public section

open Finset

namespace Erdos1160

open Higman

/-- The quotient dimension, Frattini dimension and excluded sum budget. -/
structure MiddleCumulativeRow where
  d : ℕ
  k : ℕ
  upper : ℕ

/-- A strict fraction of the ordinary Higman count as an integer budget. -/
def middleCumulativeFractionBudget (d k numerator denominator : ℕ) : ℕ :=
  (numerator * (∏ i : Fin k, (2 ^ (d * (d + 1) / 2) - 2 ^ i.val)) - 1) /
    (denominator * (glCard d * glCard k))

/-- The row budgets for exponents 12 through 28.
Use the exact upper sums through 20, the power-of-two ceilings through 24,
and the strict fractions of the ordinary Higman lower bound thereafter. -/
def middleCumulativeRow (m : ℕ) : MiddleCumulativeRow :=
  match m with
  | 12 => ⟨7, 5, 38720963365716016174⟩
  | 13 => ⟨8, 5, 11470028376828314808914550929⟩
  | 14 => ⟨9, 5, 5413562925367490059051426330292230884⟩
  | 15 => ⟨9, 6, 37170609485328946648252882687988889874290532285⟩
  | 16 => ⟨10, 6, 215081909041224682701240079411230643877483329633942549523022⟩
  | 17 => ⟨11, 6, 4374814715028443673876466554134367165185133067211698733230602926277414803⟩
  | 18 => ⟨11, 7, 92100264361481478130134012921820043359251524386267979352877477078536047058789050488630446⟩
  | 19 =>
    ⟨12, 7,
      77814620054123626115711395166545546518255366969858002846567170481270379921987704945530735357257217427233571⟩
  | 20 =>
    ⟨13, 7,
      4411291707170282291289446806086675939281772499055276003976397515835697691569241297273686172868257036256161411874263881736536164⟩
  | 21 => ⟨13, 8, 2 ^ 495⟩
  | 22 => ⟨14, 8, 2 ^ 579⟩
  | 23 => ⟨15, 8, 2 ^ 674⟩
  | 24 => ⟨15, 9, 2 ^ 777⟩
  | 25 => ⟨16, 9, middleCumulativeFractionBudget 16 9 27 64⟩
  | 26 => ⟨17, 9, middleCumulativeFractionBudget 17 9 3 16⟩
  | 27 => ⟨17, 10, middleCumulativeFractionBudget 17 10 15 64⟩
  | 28 => ⟨18, 10, middleCumulativeFractionBudget 18 10 15 64⟩
  | _ => ⟨0, 0, 0⟩

set_option exponentiation.threshold 2048 in
/-- Every recorded budget is below the disjoint Higman lower bound. -/
theorem middleCumulativeRow_arithmetic : ∀ m < 29, 12 ≤ m →
    let row := middleCumulativeRow m
    let D := row.d * (row.d + 1) / 2
    row.d + row.k = m ∧ row.k ≤ D ∧
      glCard row.d * glCard row.k * row.upper + (2 ^ row.d - 1) * 2 ^ (row.k * (D - row.d)) <
        ∏ i : Fin row.k, (2 ^ D - 2 ^ i.val) := by
  decide +kernel

/-- The nonpower subtotal and the largest older dyadic count for exponents 12 through 17. -/
def earlyMiddleCountBudget (m : ℕ) : ℕ × ℕ :=
  match m with
  | 12 => (38720962821354975995, 49487367289)
  | 13 => (11470026928784600616667370525, 120670309516020598367)
  | 14 => (5379634603715691490296201513121333376, 2609870896292197596555755166992116)
  | 15 => (35212960150337721824370464545184437303846791353, 139832095356516058848744153057460897888838638)
  | 16 => (205539516595254223752591091903750782141471891788890607808957, 636159496398030596576599167165324115734095856336796114271)
  | 17 => (4038394174659922099292352497445860126244448454025137168601186758218375731, 21026283773032598411507128543031689933792788324160097789338510503689942)
  | _ => (0, 0)

set_option exponentiation.threshold 2048 in
/-- The separate early budgets give the same excluded sum as `middleCumulativeRow`. -/
theorem earlyMiddleCountBudget_combine : ∀ m < 18, 12 ≤ m →
    (earlyMiddleCountBudget m).1 + (m - 1) * (earlyMiddleCountBudget m).2 =
      (middleCumulativeRow m).upper := by
  decide +kernel

end Erdos1160
