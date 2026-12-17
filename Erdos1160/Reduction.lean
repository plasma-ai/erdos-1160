module

public import Erdos1160.HigmanBound
public import Erdos1160.OddParts
public import Erdos1160.PowerMonotone
public import Erdos1160.SmallExponents

/-!
# Assembly of the three exponent ranges

Horn's table covers the exponents up to `10`, a finite comparison covers the
exponents from `11` to `M - 1`, and the effective tail covers every exponent
from `M`. In the tail the orders with nontrivial odd part use at most
`7/8` of `g(2^m)`. The pointwise comparison then needs only monotonicity
along powers of two, which Lean proves by cancellation. The cumulative comparison also needs the smaller powers
of two to use less than `1/8`, which follows from the Higman lower bound and
the effective upper bound.
-/

@[expose] public section

open Finset

namespace Erdos1160

/-! ## The pointwise comparison -/

/-- In the effective tail, every order up to `2^m` has at most `g(2^m)` groups. -/
theorem pointwise_tail {M : ℕ} (hodd : OddPartBounds M) {m : ℕ} (hm : M ≤ m) {n : ℕ}
    (hn : 1 ≤ n) (hnm : n ≤ 2 ^ m) : g n ≤ g (2 ^ m) := by
  by_cases h1 : oddPart n = 1
  · rw [eq_two_pow_of_oddPart_eq_one h1] at hnm ⊢
    exact g_pow_mono ((Nat.pow_le_pow_iff_right (by norm_num)).1 hnm)
  · have hlt : n < 2 ^ m := by
      refine lt_of_le_of_ne hnm fun h => h1 ?_
      rw [h, oddPart_two_pow]
    have hmem : n ∈ {n ∈ Ico 1 (2 ^ m) | oddPart n ≠ 1} := by
      simp only [mem_filter, mem_Ico]
      exact ⟨⟨hn, hlt⟩, h1⟩
    have hsingle := single_le_sum (f := g) (fun _ _ => Nat.zero_le _) hmem
    have h78 := sum_oddPart_ne_one_le_seven_eighths hodd hm
    omega

/-- The finite cumulative comparison implies the finite pointwise comparison. -/
theorem finitePointwise_of_finiteCumulative {M : ℕ} (h : FiniteCumulative M) :
    FinitePointwise M := by
  intro m hm11 hmM n hn hnm
  have hmem : n ∈ Ico 1 (2 ^ m) := mem_Ico.2 ⟨hn, hnm⟩
  have hsingle := single_le_sum (f := g) (fun _ _ => Nat.zero_le _) hmem
  exact (hsingle.trans_lt (h m hm11 hmM)).le

/-! ## The cumulative comparison -/

/-- `40(k + 1) < 2^k` for every `k ≥ 9`. -/
theorem forty_mul_lt_two_pow {k : ℕ} (hk : 9 ≤ k) : 40 * (k + 1) < 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih => rw [pow_succ]; omega

/-- The Higman lower bound, proved in Lean, and the effective upper bound give
`2^k * g(2^k) ≤ C * g(2^(k+1))`. -/
theorem two_pow_mul_g_le {M C : ℕ} (hpower : PowerUpperBound M C) {k : ℕ} (hk : M ≤ k + 1)
    (hk7 : 7 ≤ k + 1) : 2 ^ k * g (2 ^ k) ≤ C * g (2 ^ (k + 1)) := by
  have hup := hpower k hk
  have hlow := higman_lower_bound hk7
  have hsplit : (2 : ℝ) ^ (higmanExponent (k + 1) - k) * 2 ^ k =
      (2 : ℝ) ^ higmanExponent (k + 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add two_pos, sub_add_cancel]
  have hreal : (2 : ℝ) ^ k * g (2 ^ k) ≤ C * g (2 ^ (k + 1)) := by
    calc (2 : ℝ) ^ k * g (2 ^ k)
        ≤ 2 ^ k * (C * 2 ^ (higmanExponent (k + 1) - k)) := by gcongr
      _ = C * 2 ^ higmanExponent (k + 1) := by rw [← hsplit]; ring
      _ ≤ C * g (2 ^ (k + 1)) := by gcongr
  exact_mod_cast hreal

/-- In the effective tail the smaller powers of two use less than `1/8` of `g(2^m)`, when the
constant satisfies `8C(k + 1) < 2^k`. -/
theorem eight_mul_sum_powers_lt {M C : ℕ} (hpower : PowerUpperBound M C)
    (hC : ∀ k, M ≤ k + 1 → 8 * C * (k + 1) < 2 ^ k) {m : ℕ} (hm10 : 10 ≤ m) (hm : M ≤ m) :
    8 * ∑ r ∈ range m, g (2 ^ r) < g (2 ^ m) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hsum : ∑ r ∈ range (k + 1), g (2 ^ r) ≤ (k + 1) * g (2 ^ k) := by
    calc ∑ r ∈ range (k + 1), g (2 ^ r) ≤ ∑ _r ∈ range (k + 1), g (2 ^ k) :=
          sum_le_sum fun r hr => g_pow_mono (by simp at hr; omega)
      _ = (k + 1) * g (2 ^ k) := by simp
  have hratio := two_pow_mul_g_le hpower hm (by omega)
  have hconst := hC k hm
  have hpos := one_le_g (n := 2 ^ (k + 1)) (by positivity)
  refine Nat.lt_of_mul_lt_mul_right (a := 2 ^ k) ?_
  calc (8 * ∑ r ∈ range (k + 1), g (2 ^ r)) * 2 ^ k
      ≤ 8 * ((k + 1) * g (2 ^ k)) * 2 ^ k := by gcongr
    _ = 8 * (k + 1) * (2 ^ k * g (2 ^ k)) := by ring
    _ ≤ 8 * (k + 1) * (C * g (2 ^ (k + 1))) := by gcongr
    _ = 8 * C * (k + 1) * g (2 ^ (k + 1)) := by ring
    _ < 2 ^ k * g (2 ^ (k + 1)) := by gcongr
    _ = g (2 ^ (k + 1)) * 2 ^ k := mul_comm _ _

/-- In the effective tail the strict cumulative comparison holds. -/
theorem cumulative_tail {M C : ℕ} (hodd : OddPartBounds M) (hpower : PowerUpperBound M C)
    (hC : ∀ k, M ≤ k + 1 → 8 * C * (k + 1) < 2 ^ k) {m : ℕ} (hm10 : 10 ≤ m) (hm : M ≤ m) :
    ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) := by
  have hsplit : ∑ n ∈ Ico 1 (2 ^ m), g n = ∑ n ∈ Ico 1 (2 ^ m) with oddPart n = 1, g n +
      ∑ n ∈ Ico 1 (2 ^ m) with oddPart n ≠ 1, g n :=
    (sum_filter_add_sum_filter_not _ _ _).symm
  have hpow := sum_oddPart_one_le g m
  have hlt := eight_mul_sum_powers_lt hpower hC hm10 hm
  have h78 := sum_oddPart_ne_one_le_seven_eighths hodd hm
  omega

end Erdos1160
