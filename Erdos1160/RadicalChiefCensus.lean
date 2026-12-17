module

public import Erdos1160.RadicalChiefCubic
import Erdos1160.CumulativeNineGroupCounts
import Erdos1160.CumulativeTen
import Erdos1160.FiniteOddNonsolvableCounts
import Erdos1160.OrderSixtyFourRankTwoDeduplicated
import Erdos1160.OrderThreeHundredEightyFourRepresentativeBound
import Erdos1160.PointwiseSeven
import all Erdos1160.OddOrderRecurrence

/-!
# A sufficient census of groups with trivial solvable radical

Write `L = log₂ d`. Completing the square in each of the three variables
shows that the cubic bound at order `d` is at least `2^(L²/3 + 3L/2)`.
A quarter of this covers `d^(1 + ⌊L/3⌋)` groups once `d ≥ 16`. The finite
counts cover all orders through 1024 without a census assumption.
-/

@[expose] public section

open Finset

namespace Erdos1160

private theorem terminal_lower {d : ℕ} (hd : 0 < d) :
    (2 : ℝ) ^ (Real.logb 2 d ^ 2 / 3 + 3 * Real.logb 2 d / 2) ≤
      (d : ℝ) ^ 2 * 2 ^ chiefCubic (d.factorization 2) (oddOrderThreeMass d)
        (oddOrderOtherMass (oddPart d)) := by
  have hf := chiefCubic_lower (Nat.cast_nonneg (α := ℝ) (d.factorization 2))
    (oddOrderThreeMass_nonneg d) (oddOrderOtherMass_nonneg (odd_oddPart hd.ne').pos.ne')
  rw [log_two_three_other hd] at hf
  have he : (d : ℝ) ^ 2 = (2 : ℝ) ^ (2 * Real.logb 2 d) := by
    rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_logb (by norm_num) (by norm_num) (by exact_mod_cast hd)]
    norm_num
  rw [he, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hf])

private theorem terminal_constant_le {b d k v : ℕ} (hd : 2 ^ k ≤ d) (hb : 4 * b ≤ 2 ^ v)
    (hv : 6 * v ≤ 2 * k ^ 2 + 9 * k) :
    (b : ℝ) * 4 ≤ (2 : ℝ) ^ (Real.logb 2 d ^ 2 / 3 + 3 * Real.logb 2 d / 2) := by
  have hd₀ : 0 < (d : ℝ) := by exact_mod_cast (Nat.two_pow_pos _).trans_le hd
  have hk : (k : ℝ) ≤ Real.logb 2 d := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hd₀, Real.rpow_natCast]
    exact_mod_cast hd
  have hv' : 6 * (v : ℝ) ≤ 2 * (k : ℝ) ^ 2 + 9 * k := by exact_mod_cast hv
  refine le_trans (b := (2 : ℝ) ^ (v : ℝ)) ?_ ?_
  · rw [Real.rpow_natCast, mul_comm]
    exact_mod_cast hb
  · apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith only [hv', hk, pow_le_pow_left₀ (Nat.cast_nonneg k) hk 2]

private theorem small_terminal_le {d : ℕ} (hd : 1 < d) (hd' : d ≤ 1024)
    (hs : 2 < d.primeFactors.card) :
    (g d : ℝ) * 4 ≤ (2 : ℝ) ^ (Real.logb 2 d ^ 2 / 3 + 3 * Real.logb 2 d / 2) := by
  have h₁₆ : 16 ≤ d := by
    have h : ∀ j ∈ range 16, j.primeFactors.card ≤ 2 := by decide +kernel
    exact le_of_not_gt fun he => hs.not_ge (h _ (mem_range.mpr he))
  have h₂₅₆ : d ≠ 256 := by rintro rfl; exact hs.not_ge (by decide +kernel)
  have h₅₁₂ : d ≠ 512 := by rintro rfl; exact hs.not_ge (by decide +kernel)
  have h₁₀₂₄ : d ≠ 1024 := by rintro rfl; exact hs.not_ge (by decide +kernel)
  by_cases h₆ : d ≤ 64
  · have h := (pointwise_le_six (m := 6) (by omega : 0 < d) h₆ le_rfl).trans g_sixty_four_le_267
    exact terminal_constant_le (k := 4) (v := 11) h₁₆ (by omega) (by decide)
  by_cases h₇ : d ≤ 128
  · have h := (pointwise_le_seven (m := 7) (by omega : 0 < d) h₇ le_rfl).trans
      g_one_hundred_twenty_eight_le_92480
    exact terminal_constant_le (k := 6) (v := 19) (by omega) (by omega) (by decide)
  by_cases h₉ : d < 512
  · have hmem : d ∈ (Ico 1 (2 ^ 9)).erase (2 ^ (9 - 1)) :=
      mem_erase.mpr ⟨h₂₅₆, mem_Ico.mpr ⟨by omega, h₉⟩⟩
    have h := (single_le_sum (f := g) (fun _ _ => Nat.zero_le _) hmem).trans
      cumulative_nine_without_predecessor_le_8232168
    exact terminal_constant_le (k := 7) (v := 25) (by omega) (by omega) (by decide)
  have hmem : d ∈ (Ico 1 (2 ^ 10)).erase (2 ^ (10 - 1)) :=
    mem_erase.mpr ⟨h₅₁₂, mem_Ico.mpr ⟨by omega, by omega⟩⟩
  have h := (single_le_sum (f := g) (fun _ _ => Nat.zero_le _) hmem).trans
    cumulativeWithoutPredecessor_ten_le
  exact terminal_constant_le (k := 9) (v := 38) (by omega) (by omega) (by decide)

private theorem large_terminal_le {d : ℕ} (hd : 16 ≤ d) :
    (d : ℝ) ^ (1 + Nat.log 2 d / 3 : ℕ) * 4 ≤
      (2 : ℝ) ^ (Real.logb 2 d ^ 2 / 3 + 3 * Real.logb 2 d / 2) := by
  have hd₀ : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hl : 4 ≤ Real.logb 2 d := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hd₀]
    norm_num
    exact_mod_cast hd
  have he : (Nat.log 2 d : ℝ) ≤ Real.logb 2 d := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hd₀, Real.rpow_natCast]
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : d ≠ 0)
  have hq : ((Nat.log 2 d / 3 : ℕ) : ℝ) ≤ Real.logb 2 d / 3 := by
    refine (Nat.cast_div_le (α := ℝ)).trans ?_
    push_cast
    linarith
  have hpow : (d : ℝ) ^ (1 + Nat.log 2 d / 3 : ℕ) * 4 =
      (2 : ℝ) ^ (Real.logb 2 d * ((1 + Nat.log 2 d / 3 : ℕ) : ℝ) + 2) := by
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_logb (by norm_num) (by norm_num) hd₀, Real.rpow_natCast]
    norm_num
  rw [hpow]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [Nat.cast_add, Nat.cast_one]
  linarith only [hl, mul_le_mul_of_nonneg_left hq (by linarith : 0 ≤ Real.logb 2 d)]

/-- A census is needed only for groups with trivial solvable radical, only
at divisors of the given order, and only above 1024. -/
theorem radical_quotient_count_le_of_large_orders (P : FiniteGrp.{0} → Prop)
    (hP : ∀ E F : FiniteGrp.{0}, (E ≃* F) → (P E ↔ P F)) {n : ℕ} (hn : 0 < n)
    (hc : ∀ d, d ∣ n → 1024 < d → 2 < d.primeFactors.card →
      (gWith (fun G => solvableRadical G = ⊥ ∧ P G) d : ℝ) ≤
        (d : ℝ) ^ 2 * 2 ^ chiefCubic (d.factorization 2) (oddOrderThreeMass d)
          (oddOrderOtherMass (oddPart d)) / 4) :
    (gWith (HasSolvableRadicalQuotientIn P) n : ℝ) ≤ (2 : ℝ) ^ (2 * Real.logb 2 n +
      chiefCubic (n.factorization 2) (oddOrderThreeMass n) (oddOrderOtherMass (oddPart n))) := by
  apply radical_quotient_count_le_log_cubic P hP hn
  intro d hd h₁
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
  by_cases hs : d.primeFactors.card ≤ 2
  · have hz : gWith (fun G => solvableRadical G = ⊥ ∧ P G) d = 0 := by
      change (classesWith _ d).ncard = 0
      rw [Set.ncard_eq_zero (classesWith_finite _ _)]
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨G, ⟨hG, hr, _⟩, rfl⟩
      let : Group.IsSolvable G := isSolvable_of_primeFactors_card_le_two G (hG ▸ hs)
      have ht := le_solvableRadical (⊤ : Subgroup G)
      rw [hr] at ht
      have he := Subgroup.card_le_of_le ht
      rw [Subgroup.card_top, Subgroup.card_bot, hG] at he
      omega
    rw [hz, Nat.cast_zero, zero_mul]
    positivity
  by_cases ht : d ≤ 1024
  · refine le_trans ?_ ((small_terminal_le h₁ ht (by omega)).trans (terminal_lower (by omega)))
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast restricted_count_le _ d) (by norm_num)
  exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mp (hc d hd (by omega) (by omega))

/-- A sufficient integral bound on the radical-free classes at each large divisor. -/
theorem radical_quotient_count_le_of_census (P : FiniteGrp.{0} → Prop)
    (hP : ∀ E F : FiniteGrp.{0}, (E ≃* F) → (P E ↔ P F)) {n : ℕ} (hn : 0 < n)
    (hc : ∀ d, d ∣ n → 1024 < d → 2 < d.primeFactors.card →
      gWith (fun G => solvableRadical G = ⊥ ∧ P G) d ≤ d ^ (1 + Nat.log 2 d / 3)) :
    (gWith (HasSolvableRadicalQuotientIn P) n : ℝ) ≤ (2 : ℝ) ^ (2 * Real.logb 2 n +
      chiefCubic (n.factorization 2) (oddOrderThreeMass n) (oddOrderOtherMass (oddPart n))) := by
  apply radical_quotient_count_le_of_large_orders P hP hn
  intro d hd ht hs
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
  refine le_trans ?_ ((large_terminal_le (by omega : 16 ≤ d)).trans (terminal_lower (by omega)))
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc d hd ht hs) (by norm_num)

end Erdos1160
