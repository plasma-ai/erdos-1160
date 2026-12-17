module

public import Erdos1160.LowCostSocleRemainder
public import Erdos1160.EventualBoundedOddRemainder

import all Erdos1160.LowCostSocleRemainder
import all Erdos1160.TerminalExcess
import Mathlib.Tactic.Ring

/-!
# Combining the terminal census with both bounded odd-order families

Combine three positive family counts at the original large odd-part remainder.
-/

@[expose] public section

open Filter Finset

namespace Erdos1160

/-- Two reserved bits give the terminal class a 1/256 share. -/
theorem mul_sum_binary_light_radical_quotient_in_le_of_terminal_excess_256
    {m s : ℕ} (hm : 256 ≤ m) (hs : 135 * (s+2) + 240 * m ^ 2 + 240 * m + 1080 ≤ m ^ 3)
    (P : FiniteGrp.{0} → Prop)
    (hP : ∀ E F : FiniteGrp.{0}, (E ≃* F) → (P E ↔ P F))
    (hroot : ∀ n, 0 < n → n < 2 ^ m → 17 ≤ oddPart n → 7 * n.factorization 2 ≤ 5 * m →
      ∀ d ∈ n.divisors, gWith (fun E => solvableRadical E = ⊥ ∧ P E) d ≤
        2 ^ s * chiefFactorEnvelope d) :
    256 * (∑ n ∈ Ico 1 (2 ^ m) with 17 ≤ oddPart n ∧ 7 * n.factorization 2 ≤ 5 * m,
      gWith (HasSolvableRadicalQuotientIn P) n) ≤ g (2 ^ m) := by
  classical
  let S := (Ico 1 (2 ^ m)).filter fun n => 17 ≤ oddPart n ∧ 7 * n.factorization 2 ≤ 5 * m
  let f := gWith (HasSolvableRadicalQuotientIn P)
  have hcard : S.card ≤ 2 ^ m :=
    (card_filter_le _ _).trans (by rw [Nat.card_Ico]; exact Nat.sub_le _ _)
  apply Nat.le_of_mul_le_mul_left (c := 2 ^ m) _ (Nat.two_pow_pos m)
  calc
    _ = ∑ n ∈ S, 256 * 2 ^ m * f n := by rw [← mul_sum]; ring
    _ ≤ ∑ _ ∈ S, g (2 ^ m) := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨hn', hodd, ha⟩ := mem_filter.mp hn
      obtain ⟨hn0, hnm⟩ := mem_Ico.mp hn'
      have hnpos : 0 < n := by omega
      have hdiv := gWith_radical_quotient_in_le_sum_chiefFactorEnvelope P hP
        (fun d => 2 ^ s * chiefFactorEnvelope d) n hnpos (hroot n hnpos hnm hodd ha)
      have hcount : f n ≤ n * (2 ^ s * chiefFactorEnvelope n) := by
        calc
          _ ≤ ∑ d ∈ n.divisors,
              2 ^ s * chiefFactorEnvelope d * chiefFactorEnvelope n / chiefFactorEnvelope d := hdiv
          _ = ∑ _ ∈ n.divisors, 2 ^ s * chiefFactorEnvelope n := by
              apply sum_congr rfl
              intro d hd
              have hd0 := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) hnpos
              rw [mul_right_comm, Nat.mul_div_cancel _ (chiefFactorEnvelope_pos hd0)]
          _ = n.divisors.card * (2 ^ s * chiefFactorEnvelope n) := by simp
          _ ≤ _ := Nat.mul_le_mul_right _ (Nat.card_divisors_le_self n)
      have hq := odd_oddPart hnpos.ne'
      have hlt : 2 ^ n.factorization 2 * oddPart n < 2 ^ m := by rwa [two_pow_mul_oddPart]
      have hlog := chiefFactorEnvelope_log_le_of_lt_two_pow hq hlt
      rw [two_pow_mul_oddPart] at hlog
      have hbudget := chiefFactorEnvelope_terminal_excess_le hm ha hnpos hs
        (by linarith only [hlog])
      calc
        _ ≤ 256 * 2 ^ m * (n * (2 ^ s * chiefFactorEnvelope n)) := Nat.mul_le_mul_left _ hcount
        _ ≤ 256 * 2 ^ m * (2 ^ m * (2 ^ s * chiefFactorEnvelope n)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hnm.le)
        _ = 2 ^ (s + 2 + 2 * m + 6) * chiefFactorEnvelope n := by
          rw [show s + 2 + 2 * m + 6 = s + m + m + 8 by omega, pow_add, pow_add, pow_add]
          norm_num
          ring
        _ ≤ _ := hbudget
    _ = S.card * g (2 ^ m) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hcard

def remainingAfterBoundedAndLight (L : FiniteGrp.{0} → Prop) (Q m n : ℕ) (G : FiniteGrp.{0}) : Prop :=
  largeOddPartOriginalRemainderClass n G ∧ ¬ BoundedOddPartWithFewPrimes Q n ∧
    ¬ BoundedOddPartPrimeTimesPrimePower (max Q 33) n ∧ ¬ (7*n.factorization 2 ≤ 5*m ∧ L G)

open Classical in
def LargeOddPartAfterBoundedAndLightAt (L : FiniteGrp.{0} → Prop) (Q m : ℕ) : Prop :=
  256 * (∑ n ∈ Ico 1 (2^m) with 17 ≤ oddPart n ∧ ¬ (∃ a, PrimeCofactorChain a n),
    gWith (remainingAfterBoundedAndLight L Q m n) n) ≤ 29*g (2^m)

/-- The two bounded order families each use one part in 512, and the binary-light
family may use two parts in 256. -/
theorem exists_largeOddPartRemainderBound_of_bounded_and_light {M C : ℕ}
    (hpower : PowerUpperBound M C) (Q : ℕ) (family : ℕ → FiniteGrp.{0} → Prop)
    (hlight : ∀ᶠ m : ℕ in atTop, 256 * (∑ n ∈ Ico 1 (2^m) with
      17 ≤ oddPart n ∧ 7*n.factorization 2 ≤ 5*m, gWith (family m) n) ≤ 2*g (2^m))
    (hother : ∀ᶠ m : ℕ in atTop, LargeOddPartAfterBoundedAndLightAt (family m) Q m) :
    ∃ T, LargeOddPartRemainderBound T := by
  classical
  apply eventually_atTop.1
  have hA := eventually_mul_sum_relative_bounded_odd_parts_le hpower Q 512
  have hB := eventually_mul_sum_bounded_odd_prime_times_prime_power_le hpower (max Q 33) 512
  filter_upwards [hA, hB, hlight, hother] with m hA hB hlight ho
  let A := BoundedOddPartWithFewPrimes Q
  let B := BoundedOddPartPrimeTimesPrimePower (max Q 33)
  let L := family m
  let R := remainingAfterBoundedAndLight L Q m
  let s := (Ico 1 (2^m)).filter fun n => 17 ≤ oddPart n ∧ ¬ (∃ a, PrimeCofactorChain a n)
  let fA (n : ℕ) := if A n then g n else 0
  let fB (n : ℕ) := if B n then g n else 0
  let fL (n : ℕ) := if 7*n.factorization 2 ≤ 5*m then gWith L n else 0
  have hrow (n : ℕ) :
      gWith (largeOddPartOriginalRemainderClass n) n ≤ gWith (R n) n + fA n + fB n + fL n := by
    have hall : gWith (largeOddPartOriginalRemainderClass n) n ≤ g n :=
      Set.ncard_le_ncard (Set.image_mono fun _ h => h.1) (classes_finite n)
    by_cases ha : A n
    · simp only [fA, ite_eq_left ha]
      omega
    by_cases hbb : B n
    · simp only [fB, ite_eq_left hbb]
      omega
    by_cases hl : 7*n.factorization 2 ≤ 5*m
    · let X : Fin 2 → FiniteGrp.{0} → Prop := ![R n, L]
      have hh := Higman.gWith_le_sum_of_order_cover X (n := n)
        (P := largeOddPartOriginalRemainderClass n) (by
          intro G _ hG
          by_cases hL : L G
          · exact ⟨1, hL⟩
          · exact ⟨0, hG, ha, hbb, fun h => hL h.2⟩)
      simpa [X, Fin.sum_univ_two, fA, fB, fL, ha, hbb, hl] using hh
    · have hh := Higman.gWith_le_of_order_cover (n := n)
        (P := largeOddPartOriginalRemainderClass n) (Q := R n)
        (fun _ _ hG => ⟨hG, ha, hbb, fun h => hl h.1⟩)
      simpa [fA, fB, fL, ha, hbb, hl] using hh
  have hsum : (∑ n ∈ s, gWith (largeOddPartOriginalRemainderClass n) n) ≤
      (∑ n ∈ s, gWith (R n) n) + (∑ n ∈ s, fA n) + (∑ n ∈ s, fB n) + ∑ n ∈ s, fL n := by
    simp only [← sum_add_distrib]
    exact sum_le_sum fun n _ => hrow n
  have hord (P : ℕ → Prop) [DecidablePred P] (f : ℕ → ℕ)
      (hh : 512 * (∑ n ∈ Ico 1 (2^m) with P n, f n) ≤ g (2^m)) :
      512 * (∑ n ∈ s, if P n then f n else 0) ≤ g (2^m) := by
    have hsub : s.filter P ⊆ (Ico 1 (2^m)).filter P :=
      filter_subset_filter _ (filter_subset _ _)
    have h := sum_le_sum_of_subset hsub (f := f)
    rw [sum_filter] at h
    exact (Nat.mul_le_mul_left _ h).trans hh
  have h₁ : 512 * (∑ n ∈ s, fA n) ≤ g (2^m) := hord A g hA
  have h₂ : 512 * (∑ n ∈ s, fB n) ≤ g (2^m) := hord B g hB
  have hsub : (s.filter fun n => 7*n.factorization 2 ≤ 5*m) ⊆
      ((Ico 1 (2^m)).filter fun n => 17 ≤ oddPart n ∧ 7*n.factorization 2 ≤ 5*m) := by
    intro n hn
    obtain ⟨h₁, h₂⟩ := mem_filter.mp hn
    obtain ⟨hr, ho⟩ := mem_filter.mp h₁
    exact mem_filter.mpr ⟨hr, ho.1, h₂⟩
  have h₃ : 256 * (∑ n ∈ s, fL n) ≤ 2*g (2^m) := by
    have h := sum_le_sum_of_subset hsub (f := gWith L)
    rw [sum_filter] at h
    exact (Nat.mul_le_mul_left _ h).trans hlight
  change 256 * (∑ n ∈ s, gWith (R n) n) ≤ 29*g (2^m) at ho
  change 8 * (∑ n ∈ s, gWith (largeOddPartOriginalRemainderClass n) n) ≤ g (2^m)
  omega

def remainingAfterBoundedAndSocleWith (T : ℕ → ℕ) (Q b m n : ℕ) (G : FiniteGrp.{0}) : Prop :=
  remainingAfterBoundedAndLight (HasSolvableRadicalQuotientIn (HasLowCostSocleProfileWith T b)) Q m n G

open Classical in
def LargeOddPartAfterBoundedAndLowCostSocleWithAt (T : ℕ → ℕ) (Q b m : ℕ) : Prop :=
  LargeOddPartAfterBoundedAndLightAt (HasSolvableRadicalQuotientIn (HasLowCostSocleProfileWith T b)) Q m

/-- Three independently counted families restore the original large odd-part budget. -/
theorem exists_largeOddPartRemainderBound_of_bounded_and_low_cost_socle_with {M C : ℕ}
    (T : ℕ → ℕ) (hT : ∀ r, gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) r ≤ T r)
    (hpower : PowerUpperBound M C) (Q : ℕ) (b : ℕ → ℕ)
    (hbudget : ∀ᶠ m : ℕ in atTop, 135*(b m + 2) + 240*m^2 + 240*m + 1080 ≤ m^3)
    (hother : ∀ᶠ m : ℕ in atTop, LargeOddPartAfterBoundedAndLowCostSocleWithAt T Q (b m) m) :
    ∃ T, LargeOddPartRemainderBound T := by
  apply exists_largeOddPartRemainderBound_of_bounded_and_light hpower Q
    (fun m => HasSolvableRadicalQuotientIn (HasLowCostSocleProfileWith T (b m))) ?_ hother
  filter_upwards [eventually_ge_atTop 256, hbudget] with m hm hb
  have hlight := mul_sum_binary_light_radical_quotient_in_le_of_terminal_excess_256 hm hb
    (HasLowCostSocleProfileWith T (b m)) (hasLowCostSocleProfileWith_mulEquiv_iff T (b m)) (by
      intro n hn _ _ _ d hd
      exact gWith_low_cost_radical_free_le_with T hT (b m) d
        (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) hn))
  omega


def remainingAfterBoundedAndSocle (Q b m n : ℕ) (G : FiniteGrp.{0}) : Prop :=
  remainingAfterBoundedAndSocleWith (fun r => r.factorial ^ r.primeFactorsList.length) Q b m n G

open Classical in
def LargeOddPartAfterBoundedAndLowCostSocleAt (Q b m : ℕ) : Prop :=
  LargeOddPartAfterBoundedAndLowCostSocleWithAt (fun r => r.factorial ^ r.primeFactorsList.length) Q b m

/-- Three independently counted families restore the original large odd-part budget. -/
theorem exists_largeOddPartRemainderBound_of_bounded_and_low_cost_socle {M C : ℕ}
    (hpower : PowerUpperBound M C) (Q : ℕ) (b : ℕ → ℕ)
    (hbudget : ∀ᶠ m : ℕ in atTop, 135*(b m + 2) + 240*m^2 + 240*m + 1080 ≤ m^3)
    (hother : ∀ᶠ m : ℕ in atTop, LargeOddPartAfterBoundedAndLowCostSocleAt Q (b m) m) :
    ∃ T, LargeOddPartRemainderBound T :=
  exists_largeOddPartRemainderBound_of_bounded_and_low_cost_socle_with _
    (gWith_le_regular_perm_tuples _) hpower Q b hbudget hother

/-- The largest integer excess with two bits reserved for the combined family. -/
def binaryLightSocleBits (m : ℕ) : ℕ :=
  (m^3 - (240*m^2 + 240*m + 1080)) / 135 - 2

theorem binaryLightSocleBits_budget {m : ℕ} (hm : 256 ≤ m) :
    135*(binaryLightSocleBits m + 2) + 240*m^2 + 240*m + 1080 ≤ m^3 := by
  have hl : 240*m^2 + 240*m + 1350 ≤ m^3 := by
    nlinarith only [Nat.mul_le_mul_right (m^2) hm, Nat.mul_le_mul_right m hm, hm]
  unfold binaryLightSocleBits
  omega

/-- Only the residual count and the effective 2-group estimate remain in this implication. -/
theorem exists_largeOddPartRemainderBound_of_remaining_socle_profiles {M C : ℕ}
    (hpower : PowerUpperBound M C) (Q : ℕ)
    (hother : ∀ᶠ m : ℕ in atTop,
      LargeOddPartAfterBoundedAndLowCostSocleAt Q (binaryLightSocleBits m) m) :
    ∃ T, LargeOddPartRemainderBound T :=
  exists_largeOddPartRemainderBound_of_bounded_and_low_cost_socle hpower Q binaryLightSocleBits
    ((eventually_ge_atTop 256).mono fun _ hm => binaryLightSocleBits_budget hm) hother

end Erdos1160
