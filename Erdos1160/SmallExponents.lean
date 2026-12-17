module

public import Erdos1160.Hypotheses
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Exponents up to ten from Horn's table

Assuming Horn's counts up to order `1024`, Lean checks the pointwise comparison
for every exponent `m ≤ 10` and the strict cumulative comparison for
`7 ≤ m ≤ 10`. The kernel evaluates sums and comparisons over the table, so the
checks are certificates over the stated counts.
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- A sum of table values over an initial segment of orders is the sum of a prefix. -/
theorem sum_Ico_eq_sum_take {f : ℕ → ℕ} {L : List ℕ}
    (hf : ∀ n, 1 ≤ n → n ≤ L.length → f n = L.getD (n - 1) 0) :
    ∀ k ≤ L.length, ∑ n ∈ Ico 1 (k + 1), f n = (L.take k).sum := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro hk
    rw [sum_Ico_succ_top (by omega), ih (by omega), List.sum_take_succ _ _ (by omega),
      hf (k + 1) (by omega) hk, Nat.add_sub_cancel, List.getD_eq_getElem]

/-- A bound on every entry of a prefix bounds each table value in that range. -/
theorem le_of_all_take {f : ℕ → ℕ} {L : List ℕ}
    (hf : ∀ n, 1 ≤ n → n ≤ L.length → f n = L.getD (n - 1) 0) {k c : ℕ} (hk : k ≤ L.length)
    (hall : (L.take k).all (fun x => decide (x ≤ c)) = true) {n : ℕ} (hn : 1 ≤ n)
    (hnk : n ≤ k) : f n ≤ c := by
  rw [List.all_eq_true] at hall
  rw [hf n hn (by omega), List.getD_eq_getElem _ _ (by omega)]
  have hmem : L[n - 1] ∈ L.take k := by
    rw [List.mem_iff_getElem]
    exact ⟨n - 1, by simp; omega, by simp⟩
  simpa using hall _ hmem

theorem hornTable_length : hornTable.length = 1024 := by decide +kernel

/-- Assuming Horn's counts, `g` agrees with the table entry in every order up to `1024`. -/
theorem g_eq_getD (hhorn : HornCounts) :
    ∀ n, 1 ≤ n → n ≤ hornTable.length → g n = hornTable.getD (n - 1) 0 := by
  intro n hn hle
  rw [hornTable_length] at hle
  exact hhorn n hn hle

/-- The table entries below each power of two up to `1024` are at most its entry. -/
theorem hornTable_pointwise :
    ∀ m < 11, (hornTable.take (2 ^ m)).all (fun x => decide (x ≤ hornTable.getD (2 ^ m - 1) 0)) =
      true := by
  decide +kernel

/-- The table entries below `2^m` sum to less than its entry for `7 ≤ m ≤ 10`. -/
theorem hornTable_cumulative :
    ∀ m < 11, 7 ≤ m → (hornTable.take (2 ^ m - 1)).sum < hornTable.getD (2 ^ m - 1) 0 := by
  decide +kernel

/-- Assuming Horn's counts, the pointwise comparison holds for every exponent `m ≤ 10`. -/
theorem pointwise_of_horn (hhorn : HornCounts) {m : ℕ} (hm : m ≤ 10) {n : ℕ} (hn : 1 ≤ n)
    (hnm : n ≤ 2 ^ m) : g n ≤ g (2 ^ m) := by
  have h2m : 2 ^ m ≤ 1024 := by
    calc 2 ^ m ≤ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) hm
      _ = 1024 := by norm_num
  have hlen : 2 ^ m ≤ hornTable.length := by rw [hornTable_length]; exact h2m
  rw [g_eq_getD hhorn (2 ^ m) Nat.one_le_two_pow hlen]
  exact le_of_all_take (g_eq_getD hhorn) hlen (hornTable_pointwise m (by omega)) hn hnm

/-- One-sided bounds on the subtotal and the endpoint suffice for the cumulative check. -/
theorem cumulative_of_horn_upper_and_lower {m : ℕ} (hm7 : 7 ≤ m) (hm : m ≤ 10)
    (hsubtotal : ∑ n ∈ Ico 1 (2 ^ m), g n ≤ (hornTable.take (2 ^ m - 1)).sum)
    (hpower : hornTable.getD (2 ^ m - 1) 0 ≤ g (2 ^ m)) :
    ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) :=
  hsubtotal.trans_lt ((hornTable_cumulative m (by omega) hm7).trans_le hpower)

/-- Assuming Horn's counts, the strict cumulative comparison holds for `7 ≤ m ≤ 10`. -/
theorem cumulative_of_horn (hhorn : HornCounts) {m : ℕ} (hm7 : 7 ≤ m) (hm : m ≤ 10) :
    ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) := by
  have h2m : 2 ^ m ≤ 1024 := by
    calc 2 ^ m ≤ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) hm
      _ = 1024 := by norm_num
  have hlen : 2 ^ m ≤ hornTable.length := by rw [hornTable_length]; exact h2m
  have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hsum := sum_Ico_eq_sum_take (g_eq_getD hhorn) (2 ^ m - 1) (by omega)
  rw [Nat.sub_add_cancel hpos] at hsum
  exact cumulative_of_horn_upper_and_lower hm7 hm hsum.le
    (g_eq_getD hhorn (2 ^ m) hpos hlen).ge

end Erdos1160
