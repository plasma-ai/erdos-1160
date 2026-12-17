module

public import Erdos1160.HigmanBound
public import Erdos1160.PowerMonotone
public import Erdos1160.Reduction
public import Erdos1160.TwoGroupTable

/-!
# Smaller powers of two from `m = 49` to `m = 330`

Assume the quarter-bit bounds `g(2^n)^4 ≤ 2^U(n)` of `twoGroupTable` for `47 ≤ n ≤ 329`.
Monotonicity gives `∑_{a<m} g(2^a) ≤ g(2^(m-1)) + (m-1) g(2^(m-2))`, and Higman's count
bounds `g(2^m)` below. For `51 ≤ m ≤ 330` an integer exponent comparison suffices. At
`m = 49` and `m = 50` the margin is under one bit, so Lean compares exact integers there,
using the order of `GL(n, 𝔽₂)` and the bounds to a sixteenth of a bit. In both cases
`64 * ∑_{a<m} g(2^a) < g(2^m)`, the bound that `cumulative_dyadic_49.py` checks.
-/

@[expose] public section

open Finset

namespace Erdos1160

open Higman

/-- The quarter-bit bounds on `g(2^n)` for `47 ≤ n ≤ 329`. -/
def TwoGroupCounts : Prop :=
  ∀ n, 47 ≤ n → n ≤ 329 → g (2 ^ n) ^ 4 ≤ 2 ^ twoGroupBound n

/-- The quarter-bit bounds for table indices less than `M`. -/
def TwoGroupCountsBelow (M : ℕ) : Prop :=
  ∀ n, 47 ≤ n → n ≤ 329 → n < M → g (2 ^ n) ^ 4 ≤ 2 ^ twoGroupBound n

/-- From `x^4 ≤ 2^Q` and `Q ≤ 4A`, `x ≤ 2^A`. -/
theorem le_two_pow_of_pow_four {x Q A : ℕ} (hx : x ^ 4 ≤ 2 ^ Q) (hQ : Q ≤ 4 * A) :
    x ≤ 2 ^ A := by
  by_contra h
  have h1 : (2 ^ A) ^ 4 < x ^ 4 := Nat.pow_lt_pow_left (not_le.1 h) (by norm_num)
  have h2 : 2 ^ Q ≤ (2 ^ A) ^ 4 := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- From `x^4 ≤ 2^Q < T^4`, `x < T`. -/
theorem lt_of_pow_four {x Q T : ℕ} (hx : x ^ 4 ≤ 2 ^ Q) (hT : 2 ^ Q < T ^ 4) : x < T := by
  by_contra h
  have := Nat.pow_le_pow_left (not_lt.1 h) 4
  omega

/-- The smaller powers of two sum to at most `g(2^(m-1)) + (m-1) g(2^(m-2))`. -/
theorem sum_powers_le (k : ℕ) :
    ∑ r ∈ range (k + 2), g (2 ^ r) ≤ g (2 ^ (k + 1)) + (k + 1) * g (2 ^ k) := by
  rw [sum_range_succ, add_comm]
  refine Nat.add_le_add_left ?_ _
  calc ∑ r ∈ range (k + 1), g (2 ^ r) ≤ ∑ _r ∈ range (k + 1), g (2 ^ k) :=
        sum_le_sum fun r hr => g_pow_mono (by simp at hr; omega)
    _ = (k + 1) * g (2 ^ k) := by simp

/-- The Higman exponent `kD - 1 - d² - k²` for `d = ⌊(2m-1)/3⌋` and `k = m - d`. -/
def higmanFloor (m : ℕ) : ℕ :=
  (m - (2 * m - 1) / 3) * ((2 * m - 1) / 3 * ((2 * m - 1) / 3 + 1) / 2) - 1 -
    (2 * m - 1) / 3 * ((2 * m - 1) / 3) - (m - (2 * m - 1) / 3) * (m - (2 * m - 1) / 3)

/-- The conditions checked at each `m` with `51 ≤ m ≤ 330`. -/
def genericCheck (m : ℕ) : Bool :=
  let d := (2 * m - 1) / 3
  let k := m - d
  let D := d * (d + 1) / 2
  decide (1 ≤ k) && decide (k + 1 ≤ D) && decide (1 + d * d + k * k ≤ k * D) &&
    decide (17 ≤ higmanFloor m) && decide (m ≤ 2 ^ 9) &&
    decide (twoGroupBound (m - 1) ≤ 4 * (higmanFloor m - 7)) &&
    decide (twoGroupBound (m - 2) ≤ 4 * (higmanFloor m - 17))

theorem genericCheck_true : ∀ m < 331, 51 ≤ m → genericCheck m = true := by
  decide +kernel

/-- `2^E ≤ g(2^m)` for the Higman exponent `E` of `genericCheck`. -/
theorem two_pow_higmanFloor_le {m : ℕ} (h : genericCheck m = true) :
    2 ^ higmanFloor m ≤ g (2 ^ m) := by
  simp only [genericCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hk, hD⟩, hsum⟩, -⟩, -⟩, -⟩, -⟩ := h
  have hE : higmanFloor m + (1 + (2 * m - 1) / 3 * ((2 * m - 1) / 3) +
      (m - (2 * m - 1) / 3) * (m - (2 * m - 1) / 3)) =
      (m - (2 * m - 1) / 3) * ((2 * m - 1) / 3 * ((2 * m - 1) / 3 + 1) / 2) := by
    simp only [higmanFloor]
    omega
  set d := (2 * m - 1) / 3
  have hm : d + (m - d) = m := by omega
  have hcount := two_pow_le_g_of_count hk hD
  rw [hm] at hcount
  rw [← hE, pow_add, pow_add, pow_add, pow_one] at hcount
  have hpos : 0 < 2 * (2 ^ (d * d) * 2 ^ ((m - d) * (m - d))) := by positivity
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc 2 ^ higmanFloor m * (2 * (2 ^ (d * d) * 2 ^ ((m - d) * (m - d))))
      = 2 ^ higmanFloor m * (2 * 2 ^ (d * d) * 2 ^ ((m - d) * (m - d))) := by ring
    _ ≤ 2 * (2 ^ (d * d) * 2 ^ ((m - d) * (m - d)) * g (2 ^ m)) := hcount
    _ = g (2 ^ m) * (2 * (2 ^ (d * d) * 2 ^ ((m - d) * (m - d)))) := by ring

private theorem dyadic_generic_of_counts {m : ℕ} (hU : TwoGroupCountsBelow m)
    (hm : 51 ≤ m) (hm' : m ≤ 330) :
    64 * ∑ r ∈ range m, g (2 ^ r) < g (2 ^ m) := by
  have hc := genericCheck_true m (by omega) hm
  have hlow := two_pow_higmanFloor_le hc
  simp only [genericCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, h17⟩, hm9⟩, h1⟩, h2⟩ := hc
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  rw [show k + 2 - 1 = k + 1 by omega] at h1
  rw [show k + 2 - 2 = k by omega] at h2
  have hx := le_two_pow_of_pow_four (hU (k + 1) (by omega) (by omega) (by omega)) h1
  have hy := le_two_pow_of_pow_four (hU k (by omega) (by omega) (by omega)) h2
  have hsum := sum_powers_le k
  obtain ⟨F, hF⟩ : ∃ F, higmanFloor (k + 2) = F + 17 := ⟨_, (Nat.sub_add_cancel h17).symm⟩
  have e1 : 2 ^ (F + 17 - 7) = 1024 * 2 ^ F := by
    rw [show F + 17 - 7 = F + 10 by omega, pow_add]
    ring
  have e2 : 2 ^ (F + 17 - 17) = 2 ^ F := by rw [Nat.add_sub_cancel]
  have e3 : 2 ^ (F + 17) = 131072 * 2 ^ F := by
    rw [pow_add]
    ring
  rw [hF, e1] at hx
  rw [hF, e2] at hy
  rw [hF, e3] at hlow
  have hky : (k + 1) * g (2 ^ k) ≤ 2 ^ 9 * 2 ^ F :=
    Nat.mul_le_mul (by omega) hy
  have hP : 0 < 2 ^ F := by positivity
  generalize 2 ^ F = P at hlow hx hky hP
  omega

/-- The dyadic bound for `51 ≤ m ≤ 330`. -/
theorem dyadic_generic (hU : TwoGroupCounts) {m : ℕ} (hm : 51 ≤ m) (hm' : m ≤ 330) :
    64 * ∑ r ∈ range m, g (2 ^ r) < g (2 ^ m) :=
  dyadic_generic_of_counts (fun n h47 h329 _ => hU n h47 h329) hm hm'

private theorem dyadic_small_of_counts {m : ℕ} (hU : TwoGroupCountsBelow m)
    (hm : 49 ≤ m) (hm' : m ≤ 50) :
    64 * ∑ r ∈ range m, g (2 ^ r) < g (2 ^ m) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have hsum := sum_powers_le k
  -- Bounds `x < T1` and `y < T2` to a sixteenth of a bit, and the exact Higman count.
  obtain ⟨T1, T2, d, e, hT1, hT2, hdk, hW⟩ : ∃ T1 T2 d e : ℕ,
      2 ^ twoGroupBound (k + 1) < T1 ^ 4 ∧ 2 ^ twoGroupBound k < T2 ^ 4 ∧ d + e = k + 2 ∧
      glCard d * glCard e * (64 * (T1 + (k + 1) * T2)) + 2 ^ e * 2 ^ ((e - 1) * (d * (d + 1) / 2))
        < 2 ^ (e * (d * (d + 1) / 2)) := by
    rcases (show k = 47 ∨ k = 48 by omega) with rfl | rfl
    · exact ⟨20 * 2 ^ 7655, 20 * 2 ^ 7213, 32, 17, by decide +kernel, by decide +kernel, rfl,
        by decide +kernel⟩
    · exact ⟨20 * 2 ^ 8151, 20 * 2 ^ 7655, 33, 17, by decide +kernel, by decide +kernel, rfl,
        by decide +kernel⟩
  have hx := lt_of_pow_four (hU (k + 1) (by omega) (by omega) (by omega)) hT1
  have hy := lt_of_pow_four (hU k (by omega) (by omega) (by omega)) hT2
  have hcount := higman_count_exact d e
  rw [hdk] at hcount
  have hWG : 64 * (T1 + (k + 1) * T2) < g (2 ^ (k + 2)) := by
    by_contra hG
    have := Nat.mul_le_mul_left (glCard d * glCard e) (not_lt.1 hG)
    omega
  have hky : (k + 1) * g (2 ^ k) ≤ (k + 1) * T2 := Nat.mul_le_mul_left _ hy.le
  omega

/-- The dyadic bound at `m = 49` and `m = 50`, by exact integer comparison. -/
theorem dyadic_small (hU : TwoGroupCounts) {m : ℕ} (hm : 49 ≤ m) (hm' : m ≤ 50) :
    64 * ∑ r ∈ range m, g (2 ^ r) < g (2 ^ m) :=
  dyadic_small_of_counts (fun n h47 h329 _ => hU n h47 h329) hm hm'

/-- The comparison at `m` uses only table entries below `m`. -/
theorem dyadic_powers_lt_of_counts_below {m : ℕ} (hU : TwoGroupCountsBelow m)
    (hm : 49 ≤ m) (hm' : m ≤ 330) : 64 * ∑ r ∈ range m, g (2 ^ r) < g (2 ^ m) := by
  rcases le_or_gt m 50 with h | h
  · exact dyadic_small_of_counts hU hm h
  · exact dyadic_generic_of_counts hU h hm'

/-- **Smaller powers of two.** Assuming the quarter-bit bounds, the groups of order `2^a` with
`a < m` number less than `g(2^m)/64` for every `49 ≤ m ≤ 330`. -/
theorem dyadic_powers_lt (hU : TwoGroupCounts) {m : ℕ} (hm : 49 ≤ m) (hm' : m ≤ 330) :
    64 * ∑ r ∈ range m, g (2 ^ r) < g (2 ^ m) :=
  dyadic_powers_lt_of_counts_below (fun n h47 h329 _ => hU n h47 h329) hm hm'

/-- The effective power estimate gives the same dyadic share once its constant fits. -/
theorem dyadic_powers_lt_of_powerUpperBound {M C m : ℕ} (hpower : PowerUpperBound M C)
    (hm : M ≤ m) (hm7 : 7 ≤ m) (hC : 64 * C * m < 2 ^ (m - 1)) :
    64 * ∑ r ∈ range m, g (2 ^ r) < g (2 ^ m) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hC
  have hsum : ∑ r ∈ range (k + 1), g (2 ^ r) ≤ (k + 1) * g (2 ^ k) := by
    calc ∑ r ∈ range (k + 1), g (2 ^ r) ≤ ∑ _r ∈ range (k + 1), g (2 ^ k) :=
          sum_le_sum fun _ hr => g_pow_mono (Nat.le_of_lt_succ (mem_range.mp hr))
      _ = (k + 1) * g (2 ^ k) := by simp
  have hratio := two_pow_mul_g_le hpower hm hm7
  have hpos := one_le_g (n := 2 ^ (k + 1)) (by positivity)
  refine Nat.lt_of_mul_lt_mul_right (a := 2 ^ k) ?_
  calc (64 * ∑ r ∈ range (k + 1), g (2 ^ r)) * 2 ^ k
      ≤ 64 * ((k + 1) * g (2 ^ k)) * 2 ^ k := by gcongr
    _ = 64 * (k + 1) * (2 ^ k * g (2 ^ k)) := by ring
    _ ≤ 64 * (k + 1) * (C * g (2 ^ (k + 1))) := by gcongr
    _ = 64 * C * (k + 1) * g (2 ^ (k + 1)) := by ring
    _ < 2 ^ k * g (2 ^ (k + 1)) := by gcongr
    _ = g (2 ^ (k + 1)) * 2 ^ k := mul_comm _ _

/-- A dyadic share rate bound at a positive exponent also holds at every larger exponent. -/
theorem dyadic_power_rate_mono {C K m : ℕ} (hK : 1 ≤ K) (hm : K ≤ m)
    (hC : 64 * C * K < 2 ^ (K - 1)) : 64 * C * m < 2 ^ (m - 1) := by
  induction m, hm using Nat.le_induction with
  | base => exact hC
  | succ k hk ih =>
    rw [show k + 1 - 1 = k - 1 + 1 by omega, pow_succ]
    calc 64 * C * (k + 1) ≤ 64 * C * (k * 2) := Nat.mul_le_mul_left _ (by omega)
      _ = (64 * C * k) * 2 := (mul_assoc _ _ _).symm
      _ < 2 ^ (k - 1) * 2 := Nat.mul_lt_mul_of_pos_right ih (by decide)

/-- The finite dyadic comparison uses the quarter-bit table below the effective threshold. -/
theorem dyadic_powers_lt_of_truncated_counts {M C m : ℕ} (hU : TwoGroupCountsBelow (M - 1))
    (hpower : PowerUpperBound M C) (hC : 64 * C * max 49 M < 2 ^ (max 49 M - 1))
    (hm : 49 ≤ m) (hm' : m ≤ 330) : 64 * ∑ r ∈ range m, g (2 ^ r) < g (2 ^ m) := by
  by_cases hM : M ≤ m
  · exact dyadic_powers_lt_of_powerUpperBound hpower hM (by omega)
      (dyadic_power_rate_mono (le_max_of_le_left (by decide)) (max_le hm hM) hC)
  · exact dyadic_powers_lt_of_counts_below (fun n h47 h329 hn => hU n h47 h329 (by omega)) hm hm'

end Erdos1160
