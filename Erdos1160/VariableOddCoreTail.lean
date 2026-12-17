module

public import Erdos1160.VariableOddCoreCount
public import Erdos1160.VariableOddCoreRange
public import Erdos1160.VariableOddCoreGap
public import Erdos1160.VariableOddCoreCoefficient
public import Erdos1160.RelativeDyadicGapCount
import Erdos1160.OddParts
import Erdos1160.RelativeSmallOddArithmetic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Vanishing relative count on the enlarged variable odd-part range -/

@[expose] public section

open Filter Finset

namespace Erdos1160

/-- Read the variable range at the actual order, the dyadic endpoint and its actual binary exponent. -/
def VariableOddCoreOrder (m n : ℕ) : Prop :=
  VariableOddCoreRange (n.factorization 2) (oddPart n) (m - (n.factorization 2 + 1))

open Classical in
/-- Every group on the variable range has vanishing aggregate mass with respect to its dyadic power. -/
theorem eventually_mul_sum_variable_odd_core_le {M C : ℕ} (hpower : PowerUpperBound M C) (L : ℕ) :
    ∀ᶠ m : ℕ in atTop, L * (∑ n ∈ Ico 1 (2 ^ m) with VariableOddCoreOrder m n, g n) ≤ g (2 ^ m) := by
  classical
  filter_upwards [eventually_ge_atTop (2 * M + L * C + 10000)] with m hm
  let S := (Ico 1 (2 ^ m)).filter (VariableOddCoreOrder m)
  have hcard : S.card ≤ 2 ^ m := (card_filter_le _ _).trans (by rw [Nat.card_Ico]; exact Nat.sub_le _ _)
  apply Nat.le_of_mul_le_mul_left (c := 2 ^ m) _ (Nat.two_pow_pos m)
  calc
    _ = ∑ n ∈ S, L * 2 ^ m * g n := by rw [← mul_sum]; ring
    _ ≤ ∑ _ ∈ S, g (2 ^ m) := by
      apply sum_le_sum
      intro n hn
      obtain ⟨hI, hR⟩ := mem_filter.mp hn
      obtain ⟨hn₁, hnm⟩ := mem_Ico.mp hI
      let a := n.factorization 2
      let q := oddPart n
      let t := m - (a + 1)
      have hq := odd_oddPart (by omega : n ≠ 0)
      have he : 2 ^ a * q = n := two_pow_mul_oddPart n
      have hlt : a < m := by
        apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
        exact ((Nat.le_mul_of_pos_right _ hq.pos).trans_eq he).trans_lt hnm
      have hmt : a + 1 + t = m := by dsimp [t]; omega
      change VariableOddCoreRange a q t at hR
      obtain ⟨ht, hta, hcut⟩ := hR
      have ha : 4096 ≤ a := by omega
      have hs := variable_odd_core_log_square_le ha hq.pos ⟨ht, hta, hcut⟩
      let s := q.log2 + 1
      have hz := variable_odd_core_coefficient_le_two_pow (a := a) hq
      have hgap := variable_odd_binary_heavy_cost_le_gap (q := q) (s := s) (by omega : 256 ≤ a) ht hta hs hcut
      apply count_le_of_relative_dyadic_gap hpower (by omega) (by omega)
        ((by omega : L * C ≤ m).trans (Nat.lt_two_pow_self (n := m)).le)
        (he ▸ (g_variable_odd_core_le (a := a) hq).trans (Nat.mul_le_mul_left _ hz))
      simpa only [hmt] using hgap
    _ = S.card * g (2 ^ m) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hcard

end Erdos1160
