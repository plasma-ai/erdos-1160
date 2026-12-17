module

public import Erdos1160.DyadicPowers
public import Erdos1160.Reduction
public import Erdos1160.SmallValues

/-!
# Cumulative comparison from exponent 49 to 330

The smaller powers of two contribute less than one sixty-fourth under the
quarter-bit count bounds. Prime orders contribute at most one part in 1024
by themselves. The remaining bounds are on composite odd orders and mixed
even orders.
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- Two of the three odd-order budget parts cover the composite odd orders. -/
def FiniteOddCompositeBound : Prop :=
  ∀ m, 49 ≤ m → m ≤ 330 →
    1024 * ∑ n ∈ Ico 1 (2 ^ m) with Odd n ∧ n ≠ 1 ∧ ¬ n.Prime, g n ≤ 2 * g (2 ^ m)

/-- The mixed-even allowance in units of one part in 128. -/
def finiteMixedEvenNumerator (m : ℕ) : ℕ :=
  if m ≤ 64 then 80 else if m ≤ 101 then 87 else 91

theorem finiteMixedEvenNumerator_le (m : ℕ) : finiteMixedEvenNumerator m ≤ 91 := by
  unfold finiteMixedEvenNumerator
  split_ifs <;> omega

/-- The mixed-even allowances for the three parts of the intermediate range. -/
def FiniteMixedEvenBound : Prop :=
  ∀ m, 49 ≤ m → m ≤ 330 →
    128 * ∑ n ∈ Ico 1 (2 ^ m) with Even n ∧ oddPart n ≠ 1, g n ≤
      finiteMixedEvenNumerator m * g (2 ^ m)

/-- Prime orders and order one need at most one part in 1024 of the Higman lower bound. -/
theorem prime_and_one_orders_bound_higman {m : ℕ} (hm : 10 ≤ m) :
    (1024 : ℝ) * ∑ n ∈ Ico 1 (2 ^ m) with n = 1 ∨ n.Prime, (g n : ℝ) ≤
      (2 : ℝ) ^ higmanExponent m := by
  classical
  have hsum :
      (∑ n ∈ Ico 1 (2 ^ m) with n = 1 ∨ n.Prime, g n) =
        ((Ico 1 (2 ^ m)).filter fun n => n = 1 ∨ n.Prime).card := by
    calc
      _ = ∑ n ∈ Ico 1 (2 ^ m) with n = 1 ∨ n.Prime, (1 : ℕ) := by
        refine sum_congr rfl fun n hn => ?_
        rcases (mem_filter.mp hn).2 with rfl | hn
        · exact g_one
        · exact g_prime hn
      _ = _ := by simp
  have hcard : ((Ico 1 (2 ^ m)).filter fun n => n = 1 ∨ n.Prime).card ≤ 2 ^ m :=
    (card_filter_le (Ico 1 (2 ^ m)) _).trans (by rw [Nat.card_Ico]; exact Nat.sub_le _ _)
  have hcount : 1024 * ∑ n ∈ Ico 1 (2 ^ m) with n = 1 ∨ n.Prime, g n ≤ 2 ^ (m + 10) := by
    rw [hsum]
    calc
      _ ≤ 1024 * 2 ^ m := Nat.mul_le_mul_left _ hcard
      _ = 2 ^ (m + 10) := by rw [pow_add, mul_comm]; rfl
  have hmreal : (10 : ℝ) ≤ m := by exact_mod_cast hm
  have hJ : (m : ℝ) + 10 ≤ higmanExponent m := by
    unfold higmanExponent
    nlinarith [sq_nonneg ((m : ℝ) - 10),
      mul_nonneg (sub_nonneg.mpr hmreal) (sq_nonneg ((m : ℝ) - 10))]
  calc
    _ ≤ (2 : ℝ) ^ (m + 10 : ℕ) := by exact_mod_cast hcount
    _ ≤ _ := by
      rw [← Real.rpow_natCast]
      push_cast
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hJ

/-- Prime orders and order one use at most one part in 1024 of the count at `2 ^ m`. -/
theorem prime_and_one_orders_bound {m : ℕ} (hm : 10 ≤ m) :
    1024 * ∑ n ∈ Ico 1 (2 ^ m) with n = 1 ∨ n.Prime, g n ≤ g (2 ^ m) := by
  have h := (prime_and_one_orders_bound_higman hm).trans (higman_lower_bound (by omega))
  exact_mod_cast h

/-- The odd orders are covered by the prime orders, order one, and the odd composite orders. -/
theorem sum_odd_orders_le_prime_one_add_composite (m : ℕ) :
    (∑ n ∈ Ico 1 (2 ^ m) with Odd n, g n) ≤
      (∑ n ∈ Ico 1 (2 ^ m) with n = 1 ∨ n.Prime, g n) +
      ∑ n ∈ Ico 1 (2 ^ m) with Odd n ∧ n ≠ 1 ∧ ¬ n.Prime, g n := by
  classical
  simp only [sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun n _ => ?_
  by_cases hp : n = 1 ∨ n.Prime
  · by_cases ho : Odd n <;> simp [hp, ho]
  · push Not at hp
    by_cases ho : Odd n <;> simp [ho, hp.1, hp.2]

/-- The budget for all odd orders follows from the composite odd-order bound. -/
theorem finite_odd_orders_bound {m : ℕ} (hm : 49 ≤ m) (hm' : m ≤ 330)
    (hodd : FiniteOddCompositeBound) :
    1024 * ∑ n ∈ Ico 1 (2 ^ m) with Odd n, g n ≤ 3 * g (2 ^ m) := by
  have hsplit := sum_odd_orders_le_prime_one_add_composite m
  have hp := prime_and_one_orders_bound (m := m) (by omega)
  have hc := hodd m hm hm'
  omega

/-- Combining the dyadic bound with the odd and mixed-even budgets leaves room
for a further part in 1024 in the mixed-even estimate. -/
theorem finite_cumulative_of_dyadic_budget {m : ℕ}
    (hdyadic : 64 * ∑ r ∈ range m, g (2 ^ r) < g (2 ^ m))
    (hodd : 1024 * ∑ n ∈ Ico 1 (2 ^ m) with Odd n, g n ≤ 3 * g (2 ^ m))
    (hmixed : 1024 * ∑ n ∈ Ico 1 (2 ^ m) with Even n ∧ oddPart n ≠ 1, g n ≤
      (8 * 91 + 1) * g (2 ^ m)) :
    ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) := by
  classical
  have hsplit :
      (∑ n ∈ Ico 1 (2 ^ m), g n) ≤
        (∑ n ∈ Ico 1 (2 ^ m) with oddPart n = 1, g n) +
        (∑ n ∈ Ico 1 (2 ^ m) with Odd n, g n) +
        ∑ n ∈ Ico 1 (2 ^ m) with Even n ∧ oddPart n ≠ 1, g n := by
    simp only [sum_filter, ← sum_add_distrib]
    refine sum_le_sum fun n _ => ?_
    by_cases hd : oddPart n = 1
    · simp [hd]
    · rcases Nat.even_or_odd n with he | ho
      · simp [hd, he, Nat.not_odd_iff_even.mpr he]
      · simp [hd, ho, Nat.not_even_iff_odd.mpr ho]
  have hpow := sum_oddPart_one_le g m
  omega

/-- The quarter-bit table supplies the dyadic part of the finite comparison. -/
theorem finite_cumulative_of_budgets {m : ℕ} (hm : 49 ≤ m) (hm' : m ≤ 330)
    (hU : TwoGroupCounts)
    (hodd : 1024 * ∑ n ∈ Ico 1 (2 ^ m) with Odd n, g n ≤ 3 * g (2 ^ m))
    (hmixed : 1024 * ∑ n ∈ Ico 1 (2 ^ m) with Even n ∧ oddPart n ≠ 1, g n ≤
      (8 * 91 + 1) * g (2 ^ m)) :
    ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) :=
  finite_cumulative_of_dyadic_budget (dyadic_powers_lt hU hm hm') hodd hmixed

/-- The dyadic, odd and mixed-even budgets prove the strict comparison at this exponent. -/
theorem finite_cumulative_of_bounds {m : ℕ} (hm : 49 ≤ m) (hm' : m ≤ 330)
    (hU : TwoGroupCounts) (hodd : FiniteOddCompositeBound) (hmixed : FiniteMixedEvenBound) :
    ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) := by
  have hodd' := finite_odd_orders_bound hm hm' hodd
  have hmix := hmixed m hm hm'
  have hmix' := hmix.trans (Nat.mul_le_mul_right _ (finiteMixedEvenNumerator_le m))
  exact finite_cumulative_of_budgets hm hm' hU hodd' (by omega)

/-- The intermediate range and the earlier comparisons give the finite cumulative input. -/
theorem finiteCumulative_331_of_bounds (hearly : FiniteCumulative 49)
    (hU : TwoGroupCounts) (hodd : FiniteOddCompositeBound) (hmixed : FiniteMixedEvenBound) :
    FiniteCumulative 331 := by
  intro m hm11 hm331
  by_cases hm49 : 49 ≤ m
  · exact finite_cumulative_of_bounds hm49 (by omega) hU hodd hmixed
  · exact hearly m hm11 (by omega)

end Erdos1160

/-- info: 'Erdos1160.prime_and_one_orders_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.prime_and_one_orders_bound

/-- info: 'Erdos1160.finiteCumulative_331_of_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.finiteCumulative_331_of_bounds
