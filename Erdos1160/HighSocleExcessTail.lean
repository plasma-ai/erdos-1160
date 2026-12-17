module

public import Erdos1160.HighSocleExcessCoefficient
public import Erdos1160.GeneratorRankSylowNormalizerRemainder
public import Erdos1160.BinaryHeavyMatrixCatalogue
import all Erdos1160.BinaryHeavyMatrixCatalogue
import Erdos1160.SocleProfileCount
import Erdos1160.HigmanBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Charging radical-free terminal classes to the actual binary-heavy height -/

@[expose] public section

open Finset

namespace Erdos1160

private theorem gWith_radical_quotient_le_with_terminal_excess (P : FiniteGrp.{0} → Prop)
    (hP : ∀ E F : FiniteGrp.{0}, (E ≃* F) → (P E ↔ P F)) (b : ℕ)
    (hroot : ∀ d, 0 < d → gWith (fun E => solvableRadical E = ⊥ ∧ P E) d ≤ 2 ^ b * chiefFactorEnvelope d)
    (n : ℕ) (hn : 0 < n) :
    gWith (HasSolvableRadicalQuotientIn P) n ≤ 2 ^ b * (n * chiefFactorEnvelope n) := by
  calc
    _ ≤ ∑ d ∈ n.divisors, (2 ^ b * chiefFactorEnvelope d) * chiefFactorEnvelope n / chiefFactorEnvelope d :=
      gWith_radical_quotient_in_le_sum_chiefFactorEnvelope P hP (fun d => 2 ^ b * chiefFactorEnvelope d)
        n hn (fun d hd => hroot d (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) hn))
    _ = ∑ _ ∈ n.divisors, 2 ^ b * chiefFactorEnvelope n := by
      refine sum_congr rfl fun d hd => ?_
      rw [show 2 ^ b * chiefFactorEnvelope d * chiefFactorEnvelope n =
        2 ^ b * chiefFactorEnvelope n * chiefFactorEnvelope d by ac_rfl]
      exact Nat.mul_div_cancel _ (chiefFactorEnvelope_pos (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) hn))
    _ = n.divisors.card * (2 ^ b * chiefFactorEnvelope n) := by simp
    _ ≤ n * (2 ^ b * chiefFactorEnvelope n) := Nat.mul_le_mul_right _ (Nat.card_divisors_le_self n)
    _ = _ := by ac_rfl

private theorem high_socle_excess_order_count_le (f F : ℕ → ℕ) {M C L m n U : ℕ}
    (hpower : PowerUpperBound M C) (hM : M ≤ max 417 (5 * m / 7 + 2))
    (hbudget : L * C ≤ 2 ^ m)
    (hU : U ≤ highSocleCoreCutoff (n.factorization 2) m)
    (hstruct : ∀ a q, Odd q → f (2 ^ a * q) ≤ g (2 ^ a) *
      ∑ u ∈ range (min a U + 1), F (2 ^ u * q) *
        2 ^ (a * u + (a - u) ^ 2 * q.primeFactors.card + 2 * (a - u) * q.primeFactorsList.length))
    (hcount : ∀ k, 0 < k → F k ≤ 2 ^ highSocleExcessBits (n.factorization 2) m * (k * chiefFactorEnvelope k))
    (hn : 0 < n) (hnm : n < 2 ^ m) (hs : 165 ≤ (oddPart n).log2)
    (hheavy : 5 * m < 7 * n.factorization 2) :
    L * 2 ^ m * f n ≤ g (2 ^ m) := by
  let a := n.factorization 2
  let q := oddPart n
  have hq := odd_oddPart hn.ne'
  have heq : 2 ^ a * q = n := two_pow_mul_oddPart n
  have hstep : a + q.log2 < m := by
    apply (Nat.pow_lt_pow_iff_right (show 1 < (2 : ℕ) by decide)).mp
    rw [pow_add]
    exact (Nat.mul_le_mul_left _ (Nat.log2_self_le hq.pos.ne')).trans_lt (heq.symm ▸ hnm)
  have hs' : 165 ≤ q.log2 := hs
  have hm : 7 ≤ m := by omega
  have hheavy' : 5 * m < 7 * a := hheavy
  have ha : M ≤ a + 1 := hM.trans (max_le (by omega) (by omega))
  let K : ℕ := ∑ u ∈ range (min a U + 1), F (2 ^ u * q) *
    2 ^ (a * u + (a - u) ^ 2 * q.primeFactors.card + 2 * (a - u) * q.primeFactorsList.length)
  have hbound : f n ≤ g (2 ^ a) * K := by
    have h := hstruct a q hq
    rwa [heq] at h
  have hcoef := high_socle_excess_coefficient_le_of_cutoff F hq hs (heq.symm ▸ hnm) hheavy hU hcount
  have htwo : (0 : ℝ) < 2 := by norm_num
  have hrealCount : (f n : ℝ) ≤ C * (2 : ℝ) ^ (higmanExponent m - 2 * (m : ℝ)) := by
    calc
      _ ≤ (g (2 ^ a) : ℝ) * K := by exact_mod_cast hbound
      _ ≤ (C * (2 : ℝ) ^ (higmanExponent (a + 1) - (a : ℝ))) *
          (2 : ℝ) ^ (higmanExponent m - higmanExponent (a + 1) - 2 * m) :=
        mul_le_mul (hpower a ha) hcoef (by positivity) (by positivity)
      _ = C * (2 : ℝ) ^ (higmanExponent m - (a : ℝ) - 2 * m) := by
        rw [mul_assoc, ← Real.rpow_add htwo]
        congr 2
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (by linarith only [Nat.cast_nonneg (α := ℝ) a]))
        (by positivity)
  have hbudgetR : (L : ℝ) * C ≤ (2 : ℝ) ^ (m : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hbudget
  have hreal : (L : ℝ) * (2 : ℝ) ^ (m : ℝ) * f n ≤ g (2 ^ m) := by
    calc
      _ ≤ (L : ℝ) * (2 : ℝ) ^ (m : ℝ) *
          (C * (2 : ℝ) ^ (higmanExponent m - 2 * (m : ℝ))) := by gcongr
      _ = ((L : ℝ) * C) * ((2 : ℝ) ^ (m : ℝ) *
          (2 : ℝ) ^ (higmanExponent m - 2 * (m : ℝ))) := by ring
      _ ≤ (2 : ℝ) ^ (m : ℝ) * ((2 : ℝ) ^ (m : ℝ) *
          (2 : ℝ) ^ (higmanExponent m - 2 * (m : ℝ))) :=
        mul_le_mul_of_nonneg_right hbudgetR (by positivity)
      _ = (2 : ℝ) ^ higmanExponent m := by
        rw [← Real.rpow_add htwo, ← Real.rpow_add htwo]
        congr 1
        ring
      _ ≤ _ := higman_lower_bound hm
  rw [Real.rpow_natCast] at hreal
  exact_mod_cast hreal

/-- Each ambient order uses its own allowance for the restricted radical quotient. -/
theorem mul_sum_high_socle_excess_le_of_core_cutoff (P : ℕ → FiniteGrp.{0} → Prop)
    (hP : ∀ b (E F : FiniteGrp.{0}), (E ≃* F) → (P b E ↔ P b F))
    (hroot : ∀ b d, 0 < d → gWith (fun E => solvableRadical E = ⊥ ∧ P b E) d ≤
      2 ^ b * chiefFactorEnvelope d)
    {M C L m : ℕ} (hpower : PowerUpperBound M C) (hM : M ≤ max 417 (5 * m / 7 + 2))
    (U : ℕ → ℕ) (hU : ∀ n, 0 < n → n < 2 ^ m → U n ≤ highSocleCoreCutoff (n.factorization 2) m)
    (hbudget : L * C ≤ 2 ^ m) :
    L * (∑ n ∈ Ico 1 (2 ^ m) with 165 ≤ (oddPart n).log2 ∧ 5 * m < 7 * n.factorization 2,
      gWith (HasBoundedCoreWithRadicalQuotientIn (P (highSocleExcessBits (n.factorization 2) m)) (U n)) n) ≤
        g (2 ^ m) := by
  let S := (Ico 1 (2 ^ m)).filter fun n => 165 ≤ (oddPart n).log2 ∧ 5 * m < 7 * n.factorization 2
  let b (n : ℕ) := highSocleExcessBits (n.factorization 2) m
  let f (n : ℕ) := gWith (HasBoundedCoreWithRadicalQuotientIn (P (b n)) (U n)) n
  have hsize : S.card ≤ 2 ^ m := (card_filter_le _ _).trans (by rw [Nat.card_Ico]; exact Nat.sub_le _ _)
  apply Nat.le_of_mul_le_mul_left (c := 2 ^ m) _ (Nat.two_pow_pos m)
  calc
    _ = ∑ n ∈ S, L * 2 ^ m * f n := by rw [← mul_sum]; ring
    _ ≤ ∑ _ ∈ S, g (2 ^ m) := by
      apply sum_le_sum
      intro n hn
      obtain ⟨hnI, hs, hheavy⟩ := mem_filter.mp hn
      obtain ⟨hn1, hnm⟩ := mem_Ico.mp hnI
      let R := P (b n)
      let F := gWith (HasSolvableRadicalQuotientIn R)
      let gR (k : ℕ) := gWith (HasBoundedCoreWithRadicalQuotientIn R (U n)) k
      exact high_socle_excess_order_count_le gR F hpower hM hbudget (hU n (by omega) hnm)
        (fun _ _ hq => gWith_bounded_core_and_radical_quotient_le R (hP (b n)) (U n) hq)
        (gWith_radical_quotient_le_with_terminal_excess R (hP (b n)) (b n) (hroot (b n)))
        (by omega) hnm hs hheavy
    _ = S.card * g (2 ^ m) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hsize

/-- Each ambient order uses its own allowance for the restricted radical quotient. -/
theorem mul_sum_high_socle_excess_le (P : ℕ → FiniteGrp.{0} → Prop)
    (hP : ∀ b (E F : FiniteGrp.{0}), (E ≃* F) → (P b E ↔ P b F))
    (hroot : ∀ b d, 0 < d → gWith (fun E => solvableRadical E = ⊥ ∧ P b E) d ≤
      2 ^ b * chiefFactorEnvelope d)
    {M C L m : ℕ} (hpower : PowerUpperBound M C) (hM : M ≤ max 417 (5 * m / 7 + 2))
    (hbudget : L * C ≤ 2 ^ m) :
    L * (∑ n ∈ Ico 1 (2 ^ m) with 165 ≤ (oddPart n).log2 ∧ 5 * m < 7 * n.factorization 2,
      gWith (HasSmallCoreWithRadicalQuotientIn (P (highSocleExcessBits (n.factorization 2) m)) n) n) ≤
        g (2 ^ m) := by
  refine mul_sum_high_socle_excess_le_of_core_cutoff P hP hroot hpower hM
    (fun n => 2 * (oddPart n).log2 + 1) ?_ hbudget
  intro n hn hnm
  exact small_core_cutoff_le_highSocleCoreCutoff (odd_oddPart hn.ne').pos
    ((two_pow_mul_oddPart n).trans_lt hnm)

/-- The terminal profile can spend the cubic and quadratic-in-the-binary-exponent surplus. -/
theorem mul_sum_high_socle_excess_normalizer_profiles_le {M C L m : ℕ}
    (hpower : PowerUpperBound M C) (hM : M ≤ max 417 (5 * m / 7 + 2)) (hbudget : L * C ≤ 2 ^ m) :
    L * (∑ n ∈ Ico 1 (2 ^ m) with 165 ≤ (oddPart n).log2 ∧ 5 * m < 7 * n.factorization 2,
      gWith (HasSmallCoreWithRadicalQuotientIn
        (HasLowCostSocleProfileWith rankSylowNormalizerSimpleCensus (highSocleExcessBits (n.factorization 2) m)) n) n) ≤
      g (2 ^ m) :=
  mul_sum_high_socle_excess_le (HasLowCostSocleProfileWith rankSylowNormalizerSimpleCensus)
    (hasLowCostSocleProfileWith_mulEquiv_iff _) (gWith_low_cost_radical_free_le_with _
      gWith_simple_le_rankSylowNormalizerSimpleCensus) hpower hM hbudget

/-- No structural conditions on the terminal group are needed when its entire regular
permutation census fits the actual row allowance. -/
def HasAffordableTerminalOrder (b : ℕ) (E : FiniteGrp.{0}) : Prop :=
  let d := Nat.card E
  d.factorial ^ d.primeFactorsList.length ≤ 2 ^ b * chiefFactorEnvelope d

/-- A bit-length bound suffices for the full regular census at this terminal order. -/
theorem hasAffordableTerminalOrder_of_bits {b : ℕ} (E : FiniteGrp.{0})
    (h : Nat.card E * ((Nat.card E).log2 + 1) ^ 2 ≤ b) : HasAffordableTerminalOrder b E := by
  let d := Nat.card E
  let l := d.log2 + 1
  have hd : 0 < d := Nat.card_pos
  have hsize : d ≤ 2 ^ l := Nat.lt_log2_self.le
  have hw : d.primeFactorsList.length ≤ l := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    exact (two_pow_primeFactorsList_length_le hd.ne').trans hsize
  have hpow : d.factorial ^ d.primeFactorsList.length ≤ 2 ^ b := by
    calc
      _ ≤ (d ^ d) ^ d.primeFactorsList.length := Nat.pow_le_pow_left (Nat.factorial_le_pow d) _
      _ ≤ ((2 ^ l) ^ d) ^ l := (Nat.pow_le_pow_left (Nat.pow_le_pow_left hsize _) _).trans
        (Nat.pow_le_pow_right (by positivity) hw)
      _ = 2 ^ (d * l ^ 2) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
      _ ≤ _ := Nat.pow_le_pow_right (by decide) h
  exact hpow.trans (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2 ^ b) (chiefFactorEnvelope_pos hd))

private theorem hasAffordableTerminalOrder_mulEquiv_iff (b : ℕ) (E F : FiniteGrp.{0}) (e : E ≃* F) :
    HasAffordableTerminalOrder b E ↔ HasAffordableTerminalOrder b F := by
  unfold HasAffordableTerminalOrder
  rw [Nat.card_congr e.toEquiv]

private theorem gWith_affordable_terminal_order_le (b d : ℕ) (_hd : 0 < d) :
    gWith (fun E => solvableRadical E = ⊥ ∧ HasAffordableTerminalOrder b E) d ≤
      2 ^ b * chiefFactorEnvelope d := by
  by_cases h : d.factorial ^ d.primeFactorsList.length ≤ 2 ^ b * chiefFactorEnvelope d
  · exact (gWith_le_regular_perm_tuples _ d).trans h
  · have hz : gWith (fun E => solvableRadical E = ⊥ ∧ HasAffordableTerminalOrder b E) d = 0 := by
      change (classesWith _ d).ncard = 0
      rw [Set.ncard_eq_zero (classesWith_finite _ _)]
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨E, ⟨hE, _, hcost⟩, _⟩
      exact h (by simpa only [HasAffordableTerminalOrder, hE] using hcost)
    rw [hz]
    exact Nat.zero_le _

theorem mul_sum_high_socle_excess_regular_orders_le {M C L m : ℕ}
    (hpower : PowerUpperBound M C) (hM : M ≤ max 417 (5 * m / 7 + 2)) (hbudget : L * C ≤ 2 ^ m) :
    L * (∑ n ∈ Ico 1 (2 ^ m) with 165 ≤ (oddPart n).log2 ∧ 5 * m < 7 * n.factorization 2,
      gWith (HasSmallCoreWithRadicalQuotientIn
        (HasAffordableTerminalOrder (highSocleExcessBits (n.factorization 2) m)) n) n) ≤ g (2 ^ m) :=
  mul_sum_high_socle_excess_le HasAffordableTerminalOrder hasAffordableTerminalOrder_mulEquiv_iff
    gWith_affordable_terminal_order_le hpower hM hbudget

/-- The terminal profile can spend the cubic and quadratic-in-the-binary-exponent surplus. -/
theorem mul_sum_wide_core_socle_normalizer_profiles_le {M C L m : ℕ}
    (hpower : PowerUpperBound M C) (hM : M ≤ max 417 (5 * m / 7 + 2)) (hbudget : L * C ≤ 2 ^ m) :
    L * (∑ n ∈ Ico 1 (2 ^ m) with 165 ≤ (oddPart n).log2 ∧ 5 * m < 7 * n.factorization 2,
      gWith (HasBoundedCoreWithRadicalQuotientIn
        (HasLowCostSocleProfileWith rankSylowNormalizerSimpleCensus
          (highSocleExcessBits (n.factorization 2) m)) (highSocleCoreCutoff (n.factorization 2) m)) n) ≤
      g (2 ^ m) :=
  mul_sum_high_socle_excess_le_of_core_cutoff (HasLowCostSocleProfileWith rankSylowNormalizerSimpleCensus)
    (hasLowCostSocleProfileWith_mulEquiv_iff _) (gWith_low_cost_radical_free_le_with _
      gWith_simple_le_rankSylowNormalizerSimpleCensus) hpower hM _ (fun _ _ _ => le_rfl) hbudget

theorem mul_sum_wide_core_socle_regular_orders_le {M C L m : ℕ}
    (hpower : PowerUpperBound M C) (hM : M ≤ max 417 (5 * m / 7 + 2)) (hbudget : L * C ≤ 2 ^ m) :
    L * (∑ n ∈ Ico 1 (2 ^ m) with 165 ≤ (oddPart n).log2 ∧ 5 * m < 7 * n.factorization 2,
      gWith (HasBoundedCoreWithRadicalQuotientIn
        (HasAffordableTerminalOrder (highSocleExcessBits (n.factorization 2) m))
        (highSocleCoreCutoff (n.factorization 2) m)) n) ≤ g (2 ^ m) :=
  mul_sum_high_socle_excess_le_of_core_cutoff HasAffordableTerminalOrder hasAffordableTerminalOrder_mulEquiv_iff
    gWith_affordable_terminal_order_le hpower hM _ (fun _ _ _ => le_rfl) hbudget

end Erdos1160

/-- info: 'Erdos1160.mul_sum_high_socle_excess_normalizer_profiles_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_sum_high_socle_excess_normalizer_profiles_le
