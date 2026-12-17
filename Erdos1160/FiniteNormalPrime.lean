module

public import Erdos1160.FiniteRange
public import Erdos1160.NormalPrime
public import Erdos1160.OddParts

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Normal odd prime-order Sylow contributions in the finite range

The prime-order extension estimate bounds each contribution at
`n = p * 2^a < 2^m` by `2^a * g (2^a)`. There are at most `2^m`
orders and all these `a` are at most `m - 2`. The quarter-bit table gives
the exponent gap needed even after summing this uniform bound.
-/

@[expose] public section

open Finset

namespace Erdos1160

open Higman

private theorem finiteNormalPrimeCheck : ∀ m < 331, 49 ≤ m →
    2 * m + 10 ≤ higmanFloor m ∧
      twoGroupBound (m - 2) ≤ 4 * (higmanFloor m - (2 * m + 10)) := by
  decide +kernel

set_option exponentiation.threshold 12000 in
private theorem finite_higman_floor_lower {m : ℕ} (hm : 49 ≤ m) (hm' : m ≤ 330) :
    2 ^ higmanFloor m ≤ g (2 ^ m) := by
  by_cases hm51 : 51 ≤ m
  · exact two_pow_higmanFloor_le (genericCheck_true m (by omega) hm51)
  rcases (show m = 49 ∨ m = 50 by omega) with rfl | rfl
  · exact (two_pow_lt_g_of_count 32 17 7662 (by decide +kernel)).le
  · exact (two_pow_lt_g_of_count 33 17 8158 (by decide +kernel)).le

private theorem gWith_normal_prime_le {m n : ℕ} (hn : 1 ≤ n) (hnm : n < 2 ^ m) :
    gWith (fun G => (oddPart n).Prime ∧ HasNormalPrime (oddPart n) G) n ≤
      2 ^ m * g (2 ^ (m - 2)) := by
  let p := oddPart n
  by_cases hp : p.Prime
  · have hpodd : Odd p := odd_oddPart (by omega)
    have hcop : p.Coprime 2 := (Nat.coprime_two_left.2 hpodd).symm
    let a := n.factorization 2
    have horder : p * 2 ^ a = n := (mul_comm _ _).trans (two_pow_mul_oddPart n)
    have ha : a + 1 < m := by
      apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      calc
        _ = 2 * 2 ^ a := by rw [pow_succ, mul_comm]
        _ ≤ p * 2 ^ a := Nat.mul_le_mul_right _ hp.two_le
        _ = n := horder
        _ < _ := hnm
    let : Fact p.Prime := ⟨hp⟩
    calc
      _ = gWith (HasNormalPrime p) n := by
        change gWith (fun G => p.Prime ∧ HasNormalPrime p G) n = _
        simp [hp]
      _ ≤ 2 ^ a * g (2 ^ a) := horder ▸ normal_prime_classes_le p (2 ^ a) (hcop.pow_right a)
      _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) (g_pow_mono (by omega))
  · change gWith (fun G => p.Prime ∧ HasNormalPrime p G) n ≤ _
    simp [gWith, hp]

/-- A uniform bound on the mixed-even normal prime Sylow contribution. -/
theorem mixed_even_normal_prime_uniform_bound (m : ℕ) :
    1024 * (∑ n ∈ Ico 1 (2 ^ m) with Even n ∧ oddPart n ≠ 1,
      gWith (fun G => (oddPart n).Prime ∧ HasNormalPrime (oddPart n) G) n) ≤
        1024 * 2 ^ (2 * m) * g (2 ^ (m - 2)) := by
  classical
  let s := {n ∈ Ico 1 (2 ^ m) | Even n ∧ oddPart n ≠ 1}
  have hcard : s.card ≤ 2 ^ m :=
    (card_filter_le (Ico 1 (2 ^ m)) _).trans (by rw [Nat.card_Ico]; exact Nat.sub_le _ _)
  have hsum :
      (∑ n ∈ s, gWith (fun G => (oddPart n).Prime ∧ HasNormalPrime (oddPart n) G) n) ≤
        2 ^ m * (2 ^ m * g (2 ^ (m - 2))) := by
    calc
      _ ≤ ∑ _n ∈ s, 2 ^ m * g (2 ^ (m - 2)) :=
        sum_le_sum fun n hn ↦
          gWith_normal_prime_le (mem_Ico.mp (mem_filter.mp hn).1).1 (mem_Ico.mp (mem_filter.mp hn).1).2
      _ = s.card * (2 ^ m * g (2 ^ (m - 2))) := by simp [sum_const]
      _ ≤ _ := Nat.mul_le_mul_right _ hcard
  calc
    _ ≤ 1024 * (2 ^ m * (2 ^ m * g (2 ^ (m - 2)))) := Nat.mul_le_mul_left _ hsum
    _ = _ := by
      rw [two_mul, pow_add]
      ac_rfl

/-- The quarter-bit estimate at `m - 2` gives the normal prime allowance. -/
theorem finite_mixed_even_normal_prime_bound_of_count {m : ℕ} (hm : 49 ≤ m) (hm' : m ≤ 330)
    (hU : g (2 ^ (m - 2)) ^ 4 ≤ 2 ^ twoGroupBound (m - 2)) :
    1024 * (∑ n ∈ Ico 1 (2 ^ m) with Even n ∧ oddPart n ≠ 1,
      gWith (fun G => (oddPart n).Prime ∧ HasNormalPrime (oddPart n) G) n) ≤ g (2 ^ m) := by
  have hcheck := finiteNormalPrimeCheck m (by omega) hm
  have hgroups := le_two_pow_of_pow_four hU hcheck.2
  calc
    _ ≤ 1024 * 2 ^ (2 * m) * g (2 ^ (m - 2)) := mixed_even_normal_prime_uniform_bound m
    _ ≤ 1024 * 2 ^ (2 * m) * 2 ^ (higmanFloor m - (2 * m + 10)) := Nat.mul_le_mul_left _ hgroups
    _ = 2 ^ higmanFloor m := by
      change 2 ^ 10 * 2 ^ (2 * m) * 2 ^ (higmanFloor m - (2 * m + 10)) = _
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    _ ≤ _ := finite_higman_floor_lower hm hm'

/-- In the finite range the whole mixed-even normal prime Sylow family uses at
most one part in 1024 of the count at the upper power of two. -/
theorem finite_mixed_even_normal_prime_bound {m : ℕ} (hm : 49 ≤ m) (hm' : m ≤ 330)
    (hU : TwoGroupCounts) :
    1024 * (∑ n ∈ Ico 1 (2 ^ m) with Even n ∧ oddPart n ≠ 1,
      gWith (fun G => (oddPart n).Prime ∧ HasNormalPrime (oddPart n) G) n) ≤ g (2 ^ m) :=
  finite_mixed_even_normal_prime_bound_of_count hm hm' (hU (m - 2) (by omega) (by omega))

private theorem higman_exponent_gap_normal_prime {m : ℕ} (hm : 49 ≤ m) :
    2 * (m : ℝ) + 12 ≤ higmanExponent m - higmanExponent (m - 1) := by
  have hmR : (49 : ℝ) ≤ m := by exact_mod_cast hm
  have hm₀ : 0 ≤ (m : ℝ) := by positivity
  unfold higmanExponent
  rw [Nat.cast_sub (by omega : 1 ≤ m)]
  norm_num
  nlinarith only [hmR, mul_nonneg (sub_nonneg.mpr hmR) hm₀]

/-- Beyond the cutoff for the effective power bound, the Higman exponent gap
gives the same normal prime allowance. -/
theorem late_mixed_even_normal_prime_bound {M C m : ℕ} (hm : 49 ≤ m) (hM : M ≤ m - 1)
    (hC : C ≤ 2 ^ m) (hU : PowerUpperBound M C) :
    1024 * (∑ n ∈ Ico 1 (2 ^ m) with Even n ∧ oddPart n ≠ 1,
      gWith (fun G => (oddPart n).Prime ∧ HasNormalPrime (oddPart n) G) n) ≤ g (2 ^ m) := by
  refine (mixed_even_normal_prime_uniform_bound m).trans ?_
  have hup := hU (m - 2) (by omega)
  rw [show m - 2 + 1 = m - 1 by omega] at hup
  have hC' : (C : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast hC
  let E := higmanExponent (m - 1) - ((m - 2 : ℕ) : ℝ)
  have hPow : (1024 : ℝ) * 2 ^ (2 * m) * (2 ^ m * (2 : ℝ) ^ E) =
      (2 : ℝ) ^ (higmanExponent (m - 1) + 2 * (m : ℝ) + 12) := by
    have hpart : (1024 : ℝ) * 2 ^ (2 * m) * 2 ^ m = 2 ^ ((10 : ℕ) + 2 * m + m) := by
      rw [pow_add, pow_add]
      norm_num
    rw [← mul_assoc, hpart, ← Real.rpow_natCast, ← Real.rpow_add (by norm_num : 0 < (2 : ℝ))]
    congr 1
    dsimp [E]
    push_cast
    rw [Nat.cast_sub (by omega : 2 ≤ m)]
    push_cast
    ring
  have hexp : higmanExponent (m - 1) + 2 * (m : ℝ) + 12 ≤ higmanExponent m := by
    have h := higman_exponent_gap_normal_prime hm
    linarith only [h]
  have hreal : (1024 : ℝ) * 2 ^ (2 * m) * (g (2 ^ (m - 2)) : ℝ) ≤ g (2 ^ m) := calc
    _ ≤ (1024 : ℝ) * 2 ^ (2 * m) * ((C : ℝ) * (2 : ℝ) ^ E) :=
      mul_le_mul_of_nonneg_left hup (by positivity)
    _ ≤ (1024 : ℝ) * 2 ^ (2 * m) * (2 ^ m * (2 : ℝ) ^ E) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC' (by positivity)) (by positivity)
    _ = _ := hPow
    _ ≤ (2 : ℝ) ^ higmanExponent m :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    _ ≤ _ := higman_lower_bound (by omega)
  exact_mod_cast hreal

/-- The normal prime allowance uses the table only below the effective threshold. -/
theorem finite_mixed_even_normal_prime_bound_of_truncated_counts {M C m : ℕ}
    (hU : TwoGroupCountsBelow (M - 1)) (hpower : PowerUpperBound M C)
    (hC : 64 * C * max 49 M < 2 ^ (max 49 M - 1)) (hm : 49 ≤ m) (hm' : m ≤ 330) :
    1024 * (∑ n ∈ Ico 1 (2 ^ m) with Even n ∧ oddPart n ≠ 1,
      gWith (fun G => (oddPart n).Prime ∧ HasNormalPrime (oddPart n) G) n) ≤ g (2 ^ m) := by
  by_cases hM : M ≤ m - 1
  · refine late_mixed_even_normal_prime_bound hm hM ?_ hpower
    have hrate := dyadic_power_rate_mono (le_max_of_le_left (by decide))
      (max_le hm (by omega)) hC
    calc C = C * 1 := by simp
      _ ≤ C * (64 * m) := Nat.mul_le_mul_left _ (by omega)
      _ = 64 * C * m := by ring
      _ ≤ 2 ^ (m - 1) := hrate.le
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (Nat.sub_le m 1)
  · exact finite_mixed_even_normal_prime_bound_of_count hm hm'
      (hU (m - 2) (by omega) (by omega) (by omega))

/-- The mixed-even allowance after removing groups with a normal Sylow
subgroup of odd prime order. -/
def FiniteMixedEvenResidualBound : Prop :=
  ∀ m, 49 ≤ m → m ≤ 330 →
    128 * (∑ n ∈ Ico 1 (2 ^ m) with Even n ∧ oddPart n ≠ 1,
      gWith (fun G => ¬ ((oddPart n).Prime ∧ HasNormalPrime (oddPart n) G)) n) ≤
        finiteMixedEvenNumerator m * g (2 ^ m)

/-- The normal-prime and residual mixed-even allowances give the mixed-even budget. -/
theorem finite_cumulative_of_residual_budgets {m : ℕ}
    (hdyadic : 64 * ∑ r ∈ range m, g (2 ^ r) < g (2 ^ m))
    (hodd : 1024 * ∑ n ∈ Ico 1 (2 ^ m) with Odd n, g n ≤ 3 * g (2 ^ m))
    (hnormal : 1024 * (∑ n ∈ Ico 1 (2 ^ m) with Even n ∧ oddPart n ≠ 1,
      gWith (fun G => (oddPart n).Prime ∧ HasNormalPrime (oddPart n) G) n) ≤ g (2 ^ m))
    (hmixed : 128 * (∑ n ∈ Ico 1 (2 ^ m) with Even n ∧ oddPart n ≠ 1,
      gWith (fun G => ¬ ((oddPart n).Prime ∧ HasNormalPrime (oddPart n) G)) n) ≤
        finiteMixedEvenNumerator m * g (2 ^ m)) :
    ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) := by
  refine finite_cumulative_of_dyadic_budget hdyadic hodd ?_
  have hrest := hmixed.trans (Nat.mul_le_mul_right _ (finiteMixedEvenNumerator_le m))
  have hsplit :
      (∑ n ∈ Ico 1 (2 ^ m) with Even n ∧ oddPart n ≠ 1, g n) =
        (∑ n ∈ Ico 1 (2 ^ m) with Even n ∧ oddPart n ≠ 1,
          gWith (fun G => (oddPart n).Prime ∧ HasNormalPrime (oddPart n) G) n) +
        (∑ n ∈ Ico 1 (2 ^ m) with Even n ∧ oddPart n ≠ 1,
          gWith (fun G => ¬ ((oddPart n).Prime ∧ HasNormalPrime (oddPart n) G)) n) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun n _ => ?_
    apply g_eq_gWith_add_gWith
    rintro G H ⟨e⟩ ⟨hp, N, hN, hcard⟩
    exact ⟨hp, N.map e.toMonoidHom, hN.map e.toMonoidHom e.surjective,
      (Nat.card_congr (e.subgroupMap N).symm.toEquiv).trans hcard⟩
  rw [hsplit]
  omega

/-- The verified normal-prime estimate and the remaining mixed-even budget
give the full comparison. -/
theorem finite_cumulative_of_residual_bounds {m : ℕ} (hm : 49 ≤ m) (hm' : m ≤ 330)
    (hU : TwoGroupCounts) (hodd : FiniteOddCompositeBound) (hmixed : FiniteMixedEvenResidualBound) :
    ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) :=
  finite_cumulative_of_residual_budgets (dyadic_powers_lt hU hm hm') (finite_odd_orders_bound hm hm' hodd)
    (finite_mixed_even_normal_prime_bound hm hm' hU) (hmixed m hm hm')

end Erdos1160

/-- info: 'Erdos1160.finite_mixed_even_normal_prime_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.finite_mixed_even_normal_prime_bound

/-- info: 'Erdos1160.late_mixed_even_normal_prime_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.late_mixed_even_normal_prime_bound
