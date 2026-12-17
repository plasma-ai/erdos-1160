module

public import Erdos1160.Hypotheses
public import Erdos1160.HigmanBound
public import Erdos1160.OddParts
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Paying for a dyadic interval using a relative group-count coefficient -/

@[expose] public section

namespace Erdos1160

private theorem scaled_count_le_of_relative_dyadic_gap {a m X z M C W r : ℕ}
    (hpower : PowerUpperBound M C) (hM : M ≤ a + 1) (hm : 7 ≤ m)
    (hscale : W * C ≤ 2 ^ r) (hcount : X ≤ g (2 ^ a) * 2 ^ z)
    (hgap : (z : ℝ) + r ≤ higmanExponent m - higmanExponent (a + 1)) : W * X ≤ g (2 ^ m) := by
  have htwo : (0 : ℝ) < 2 := by norm_num
  have hp : (g (2 ^ a) : ℝ) ≤ C * (2 : ℝ) ^ higmanExponent (a + 1) := (hpower a hM).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith [Nat.cast_nonneg (α := ℝ) a])) (by positivity))
  have hx : (X : ℝ) ≤ C * (2 : ℝ) ^ (higmanExponent m - r) := by
    have hn : (X : ℝ) ≤ (g (2 ^ a) : ℝ) * 2 ^ z := by exact_mod_cast hcount
    calc
      _ ≤ _ := hn
      _ ≤ (C * (2 : ℝ) ^ higmanExponent (a + 1)) * 2 ^ z := mul_le_mul_of_nonneg_right hp (by positivity)
      _ = C * (2 : ℝ) ^ (higmanExponent (a + 1) + (z : ℝ)) := by
        rw [mul_assoc, Real.rpow_add htwo, Real.rpow_natCast]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hgap])) (by positivity)
  have hs : (W : ℝ) * C ≤ (2 : ℝ) ^ (r : ℝ) := by rw [Real.rpow_natCast]; exact_mod_cast hscale
  have h : (W : ℝ) * (X : ℝ) ≤ g (2 ^ m) := by
    calc
      _ ≤ W * (C * (2 : ℝ) ^ (higmanExponent m - r)) := by gcongr
      _ = (W * C) * (2 : ℝ) ^ (higmanExponent m - r) := (mul_assoc _ _ _).symm
      _ ≤ (2 : ℝ) ^ (r : ℝ) * (2 : ℝ) ^ (higmanExponent m - r) :=
        mul_le_mul_of_nonneg_right hs (by positivity)
      _ = (2 : ℝ) ^ higmanExponent m := by rw [← Real.rpow_add htwo]; congr 1; ring
      _ ≤ g (2 ^ m) := higman_lower_bound hm
  exact_mod_cast h

/-- A group-count coefficient below the relative Higman gap pays for the dyadic sum and its prescribed fixed multiple. -/
theorem class_count_le_of_relative_dyadic_gap {a m X z M C L : ℕ} (hpower : PowerUpperBound M C)
    (hM : M ≤ a + 1) (hm : 7 ≤ m) (hbudget : L * C ≤ 2 ^ m) (hcount : X ≤ g (2 ^ a) * 2 ^ z)
    (hgap : (z : ℝ) + 2 * m ≤ higmanExponent m - higmanExponent (a + 1)) :
    L * 2 ^ m * X ≤ g (2 ^ m) := by
  refine scaled_count_le_of_relative_dyadic_gap hpower hM hm (r := 2 * m) ?_ hcount ?_
  · calc
      (L * 2 ^ m) * C = (L * C) * 2 ^ m := by ring
      _ ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul_right _ hbudget
      _ = 2 ^ (2 * m) := by rw [← pow_add]; congr 1; omega
  · exact_mod_cast hgap

/-- A group-count coefficient below the relative Higman gap pays for the dyadic sum and its prescribed fixed multiple. -/
theorem count_le_of_relative_dyadic_gap {a m n z M C L : ℕ} (hpower : PowerUpperBound M C)
    (hM : M ≤ a + 1) (hm : 7 ≤ m) (hbudget : L * C ≤ 2 ^ m) (hcount : g n ≤ g (2 ^ a) * 2 ^ z)
    (hgap : (z : ℝ) + 2 * m ≤ higmanExponent m - higmanExponent (a + 1)) :
    L * 2 ^ m * g n ≤ g (2 ^ m) :=
  class_count_le_of_relative_dyadic_gap hpower hM hm hbudget hcount hgap

private theorem card_le_of_fixed_binary_exponent {s : Finset ℕ} {m a : ℕ}
    (hs : s ⊆ Finset.Ico 1 (2 ^ m)) (ha : a < m) :
    (s.filter fun n => n.factorization 2 = a).card ≤ 2 ^ (m - (a + 1)) := by
  let t := m - (a + 1)
  have hspos {n : ℕ} (hn : n ∈ s) : 0 < n := (Finset.mem_Ico.mp (hs hn)).1
  have ht : a + (t + 1) = m := by dsimp [t]; omega
  rw [← Finset.card_range (2 ^ t)]
  apply Finset.card_le_card_of_injOn (fun n => oddPart n / 2)
  · intro n hn
    obtain ⟨hn, hna⟩ := Finset.mem_filter.mp hn
    rw [Finset.mem_coe, Finset.mem_range]
    have hmul : (2 : ℕ) ^ a * oddPart n < 2 ^ a * 2 ^ (t + 1) := by
      rw [← pow_add, ht, ← hna, two_pow_mul_oddPart]
      exact (Finset.mem_Ico.mp (hs hn)).2
    have hp : oddPart n < 2 ^ (t + 1) := Nat.lt_of_mul_lt_mul_left hmul
    rw [pow_succ] at hp
    change oddPart n / 2 < 2 ^ t
    omega
  · intro n hn k hk hcode
    obtain ⟨hn, hna⟩ := Finset.mem_filter.mp hn
    obtain ⟨hk, hka⟩ := Finset.mem_filter.mp hk
    obtain ⟨r, hr⟩ := odd_oddPart (hspos hn).ne'
    obtain ⟨u, hu⟩ := odd_oddPart (hspos hk).ne'
    change oddPart n / 2 = oddPart k / 2 at hcode
    have he : oddPart n = oddPart k := by omega
    calc
      n = 2 ^ a * oddPart n := hna ▸ (two_pow_mul_oddPart n).symm
      _ = 2 ^ a * oddPart k := by rw [he]
      _ = k := hka ▸ two_pow_mul_oddPart k

/-- Grouping orders by their binary exponent pays at most `2^(m-a-1)` rows for each exponent `a`. -/
theorem mul_sum_le_of_relative_dyadic_gap_by_binary_exponent {M C m L : ℕ}
    (hpower : PowerUpperBound M C) (hm : 7 ≤ m) {s : Finset ℕ} (hs : s ⊆ Finset.Ico 1 (2 ^ m))
    {f : ℕ → ℕ} (hrow : ∀ n ∈ s, let a := n.factorization 2
      M ≤ a + 1 ∧ ∃ z : ℕ, f n ≤ g (2 ^ a) * 2 ^ z ∧
        ((z + (m - (a + 1)) + Nat.clog 2 (L * m * C) : ℕ) : ℝ) ≤ higmanExponent m - higmanExponent (a + 1)) :
    L * (∑ n ∈ s, f n) ≤ g (2 ^ m) := by
  let F (a : ℕ) := s.filter (fun n => n.factorization 2 = a)
  let c := Nat.clog 2 (L * m * C)
  have hrange : ∀ n ∈ s, n.factorization 2 ∈ Finset.range m := by
    intro n hn
    obtain ⟨hpos, hlt⟩ := Finset.mem_Ico.mp (hs hn)
    have hq := odd_oddPart (show n ≠ 0 by omega)
    have hpow : (2 : ℕ) ^ n.factorization 2 < 2 ^ m :=
      ((Nat.le_mul_of_pos_right _ hq.pos).trans_eq (two_pow_mul_oddPart n)).trans_lt hlt
    exact Finset.mem_range.mpr ((Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hpow)
  have hf (a : ℕ) (ha : a ∈ Finset.range m) : L * m * (∑ n ∈ F a, f n) ≤ g (2 ^ m) := by
    let t := m - (a + 1)
    have hcard : (F a).card ≤ 2 ^ t := card_le_of_fixed_binary_exponent hs (Finset.mem_range.mp ha)
    apply Nat.le_of_mul_le_mul_left (c := 2 ^ t) _ (Nat.two_pow_pos t)
    calc
      _ = ∑ n ∈ F a, (L * m * 2 ^ t) * f n := by rw [← Finset.mul_sum]; ring
      _ ≤ ∑ _n ∈ F a, g (2 ^ m) := by
        apply Finset.sum_le_sum
        intro n hn
        obtain ⟨hn, hna⟩ := Finset.mem_filter.mp hn
        obtain ⟨hM, z, hcount, hgap⟩ := hrow n hn
        rw [hna] at hM hcount hgap
        refine scaled_count_le_of_relative_dyadic_gap hpower hM hm (r := t + c) ?_ hcount ?_
        · calc
            (L * m * 2 ^ t) * C = 2 ^ t * (L * m * C) := by ring
            _ ≤ 2 ^ t * 2 ^ c := Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide) _)
            _ = 2 ^ (t + c) := by rw [pow_add]
        · simpa only [Nat.cast_add, add_assoc, t, c] using hgap
      _ = (F a).card * g (2 ^ m) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hcard
  apply Nat.le_of_mul_le_mul_left (c := m) _ (by omega)
  calc
    _ = ∑ a ∈ Finset.range m, L * m * (∑ n ∈ F a, f n) := by
      rw [← Finset.mul_sum]
      rw [Finset.sum_fiberwise_of_maps_to hrange]
      ring
    _ ≤ ∑ _a ∈ Finset.range m, g (2 ^ m) := Finset.sum_le_sum hf
    _ = _ := by simp

end Erdos1160

/-- info: 'Erdos1160.mul_sum_le_of_relative_dyadic_gap_by_binary_exponent' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_sum_le_of_relative_dyadic_gap_by_binary_exponent
