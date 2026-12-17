module

public import Erdos1160.DyadicThreeCarry
public import Erdos1160.MiddleCumulativeComparison
public import Erdos1160.SmallValues

/-!
# Excluded count budgets for the first cumulative comparisons

The direct-product injection supplies the count at the preceding power of two.
The remaining subtotal is compared with the disjoint Higman families.
-/

@[expose] public section

open Finset

namespace Erdos1160

open Higman

/-- The dimensions and excluded subtotal caps at exponents eight through twelve. -/
def earlyCumulativeRow (m : ℕ) : MiddleCumulativeRow :=
  match m with
  | 8 => ⟨5, 3, 20920⟩
  | 9 => ⟨5, 4, 5716435⟩
  | 10 => ⟨6, 4, 47595033716⟩
  | 11 => ⟨7, 4, 1571890647151638⟩
  | 12 => ⟨7, 5, 850708378166592071801⟩
  | _ => ⟨0, 0, 0⟩

private theorem earlyCumulativeRow_arithmetic : ∀ m < 13, 8 ≤ m →
    let row := earlyCumulativeRow m
    let D := row.d * (row.d + 1) / 2
    row.d + row.k = m ∧ row.k ≤ D ∧
      glCard row.d * glCard row.k * row.upper + (2 ^ row.d - 1) * 2 ^ (row.k * (D - row.d)) <
        ∏ i : Fin row.k, (2 ^ D - 2 ^ i.val) := by
  decide +kernel

/-- An excluded subtotal bound gives the strict comparison at exponents eight through twelve. -/
theorem cumulative_of_early_count_bound {m : ℕ} (hm : 8 ≤ m) (hm' : m ≤ 12)
    (hcount : cumulativeWithoutPredecessor m ≤ (earlyCumulativeRow m).upper) :
    ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) := by
  let row := earlyCumulativeRow m
  obtain ⟨hd, hk, ha⟩ := earlyCumulativeRow_arithmetic m (by omega) hm
  change row.d + row.k = m at hd
  have hgap := lt_disjoint_higman_gap_of_certificate row.d row.k row.upper (by omega) hk ha
  rw [hd] at hgap
  exact cumulative_lt_of_without_predecessor_lt (by omega) (hcount.trans_lt hgap)

private theorem le_upper_half_of_lt_predecessor {a n : ℕ} (ha : 0 < a)
    (hn : 0 < n) (hn' : n < 2 ^ (a + 1)) :
    g n ≤ ∑ k ∈ Ico (2 ^ (a + 1) + 1) (2 ^ (a + 2)), g k := by
  by_cases hsmall : 2 * n < 2 ^ (a + 1)
  · exact (g_le_g_two_mul n).trans (le_upper_half_of_lt_predecessor ha (by omega) hsmall)
  have hlow : (2 : ℕ) ^ (a + 1) = 2 * 2 ^ a := pow_succ' 2 a
  have hhigh : (2 : ℕ) ^ (a + 2) = 4 * 2 ^ a := pow_add 2 a 2 |>.trans (mul_comm _ _)
  by_cases hpow : 2 * n = 2 ^ (a + 1)
  · have hne : n = 2 ^ a := by omega
    have hmem : 3 * 2 ^ a ∈ Ico (2 ^ (a + 1) + 1) (2 ^ (a + 2)) := by
      have hpos := Nat.two_pow_pos a
      exact mem_Ico.mpr ⟨by omega, by omega⟩
    rw [hne]
    have hthree := two_mul_g_two_pow_le_g_three_mul_two_pow ha
    exact (show g (2 ^ a) ≤ g (3 * 2 ^ a) by omega).trans
      (single_le_sum (fun _ _ => Nat.zero_le _) hmem)
  have hmem : 2 * n ∈ Ico (2 ^ (a + 1) + 1) (2 ^ (a + 2)) :=
    mem_Ico.mpr ⟨by omega, by omega⟩
  exact (g_le_g_two_mul n).trans (single_le_sum (fun _ _ => Nat.zero_le _) hmem)
termination_by 2 ^ (a + 1) - n
decreasing_by omega

/-- Doubling and the dyadic-three injection bound the lower prefix using only the upper half. -/
theorem cumulativeWithoutPredecessor_le_upper_half_mul {a : ℕ} (ha : 0 < a) :
    cumulativeWithoutPredecessor (a + 2) ≤
      2 ^ (a + 1) * ∑ n ∈ Ico (2 ^ (a + 1) + 1) (2 ^ (a + 2)), g n := by
  let upper := ∑ n ∈ Ico (2 ^ (a + 1) + 1) (2 ^ (a + 2)), g n
  have hprefix : (∑ n ∈ Ico 1 (2 ^ (a + 1)), g n) ≤ (2 ^ (a + 1) - 1) * upper := by
    calc
      _ ≤ ∑ _n ∈ Ico 1 (2 ^ (a + 1)), upper := sum_le_sum fun n hn =>
        le_upper_half_of_lt_predecessor ha (mem_Ico.mp hn).1 (mem_Ico.mp hn).2
      _ = _ := by simp only [sum_const, Nat.nsmul_eq_mul, Nat.card_Ico]
  have hsplit : cumulativeWithoutPredecessor (a + 2) = (∑ n ∈ Ico 1 (2 ^ (a + 1)), g n) + upper := by
    rw [cumulativeWithoutPredecessor_succ (m := a + 1) (by omega),
      cumulative_eq_without_predecessor_add (m := a + 1) (by omega)]
  calc
    _ ≤ (2 ^ (a + 1) - 1) * upper + upper := hsplit.le.trans (Nat.add_le_add_right hprefix _)
    _ = _ := by rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel Nat.one_le_two_pow]

set_option maxRecDepth 10000 in
/-- The exponent-eleven comparison needs only the upper-half subtotal. -/
theorem cumulative_eleven_of_upper_subtotal
    (hupper : ∑ n ∈ Ico 1025 2048, g n ≤ 1535049460109) :
    ∑ n ∈ Ico 1 (2 ^ 11), g n < g (2 ^ 11) := by
  apply cumulative_of_early_count_bound (by decide) (by decide)
  calc
    _ ≤ 1024 * ∑ n ∈ Ico 1025 2048, g n := cumulativeWithoutPredecessor_le_upper_half_mul (a := 9) (by decide)
    _ ≤ 1024 * 1535049460109 := Nat.mul_le_mul_left _ hupper
    _ ≤ _ := by decide +kernel

/-- After reserving the preceding power, the nonpower subtotal pays for the remaining dyadic orders. -/
theorem two_mul_cumulativeWithoutPredecessor_le_nonpower {m : ℕ} (hm : 2 ≤ m) :
    2 * cumulativeWithoutPredecessor m ≤ 2 + 3 * (∑ n ∈ Ico 1 (2 ^ m) with oddPart n ≠ 1, g n) := by
  have hthree : (∑ n ∈ Ico 1 (2 ^ m) with oddPart n = 3, gWith (HasNormalPrime 3) n) ≤
      ∑ n ∈ Ico 1 (2 ^ m) with oddPart n ≠ 1, g n := by
    calc
      _ ≤ ∑ n ∈ Ico 1 (2 ^ m) with oddPart n = 3, g n := sum_le_sum fun n _ =>
        Set.ncard_le_ncard (Set.image_mono (fun _ h => h.1)) (classes_finite n)
      _ ≤ _ := by
        apply sum_le_sum_of_subset
        intro n hn
        obtain ⟨hmem, hpart⟩ := mem_filter.mp hn
        exact mem_filter.mpr ⟨hmem, by omega⟩
  have hcharge := two_mul_cumulative_le_of_normal_three hm
  rw [cumulative_eq_without_predecessor_add (by omega), g_one] at hcharge
  omega

/-- The scaled nonpower subtotal also gives the strict comparison. -/
theorem cumulative_of_early_nonpower_bound {m : ℕ} (hm : 8 ≤ m) (hm' : m ≤ 12)
    (hcount : 2 + 3 * (∑ n ∈ Ico 1 (2 ^ m) with oddPart n ≠ 1, g n) ≤ 2 * (earlyCumulativeRow m).upper) :
    ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) := by
  apply cumulative_of_early_count_bound hm hm'
  have hcharge := two_mul_cumulativeWithoutPredecessor_le_nonpower (m := m) (by omega)
  omega

set_option maxRecDepth 10000 in
/-- The exponent-twelve nonpower subtotal covers the full excluded budget. -/
theorem cumulative_twelve_of_early_nonpower_bound
    (hnonpower : ∑ n ∈ Ico 1 (2 ^ 12) with oddPart n ≠ 1, g n ≤ 567138918777728047866) :
    ∑ n ∈ Ico 1 (2 ^ 12), g n < g (2 ^ 12) := by
  apply cumulative_of_early_nonpower_bound (by decide) (by decide)
  calc
    _ ≤ 2 + 3 * 567138918777728047866 := Nat.add_le_add_left (Nat.mul_le_mul_left _ hnonpower) 2
    _ ≤ _ := by decide +kernel

/-- The strict comparisons at exponents eleven and twelve supply the finite seed. -/
theorem finiteCumulative_thirteen_of_early_comparisons
    (heleven : ∑ n ∈ Ico 1 (2 ^ 11), g n < g (2 ^ 11))
    (htwelve : ∑ n ∈ Ico 1 (2 ^ 12), g n < g (2 ^ 12)) : FiniteCumulative 13 := by
  intro m hm hm'
  interval_cases m
  · exact heleven
  · exact htwelve

end Erdos1160

/-- info: 'Erdos1160.cumulative_eleven_of_upper_subtotal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.cumulative_eleven_of_upper_subtotal

/-- info: 'Erdos1160.cumulative_twelve_of_early_nonpower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.cumulative_twelve_of_early_nonpower_bound
