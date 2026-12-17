module

public import Erdos1160.BinaryLightChiefFactorTail
public import Erdos1160.GeneratorTupleQuotientCover
public import Erdos1160.SolvableRadicalChiefFactorEnvelope

import all Erdos1160.ChiefFactorEnvelopeArithmetic
import all Erdos1160.FullIndexPrimeSylowCount
import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The terminal census allowance at binary-light orders

Binary-light terminal divisor counts.
-/

@[expose] public section

open Finset

namespace Erdos1160

private theorem chiefFactorEnvelope_terminal_excess_le {m a n s : ℕ} (hm : 256 ≤ m)
    (ha : 7 * a ≤ 5 * m) (hn : 0 < n)
    (hs : 135 * s + 240 * m ^ 2 + 240 * m + 1080 ≤ m ^ 3)
    (hlog : Real.logb 2 (chiefFactorEnvelope n) ≤
      (a : ℝ) ^ 3 / 6 + ((m : ℝ) - a) ^ 3 / 15 + 4 * (m : ℝ) ^ 2 / 3 +
        2 * (a : ℝ) * m / 3) :
    2 ^ (s + 2 * m + 6) * chiefFactorEnvelope n ≤ g (2 ^ m) := by
  have hm' : (109 : ℝ) ≤ m := by exact_mod_cast (show 109 ≤ m by omega)
  have ha' : 7 * (a : ℝ) ≤ 5 * m := by exact_mod_cast ha
  have hs' : 135 * (s : ℝ) + 240 * (m : ℝ) ^ 2 + 240 * m + 1080 ≤ (m : ℝ) ^ 3 := by
    exact_mod_cast hs
  have hzero := chiefFactorPolynomial_le_at_zero_of_wide (m := m) (a := a)
    hm' (by positivity) (by linarith only [ha'])
  have htotal : Real.logb 2 (chiefFactorEnvelope n) + (s + 2 * (m : ℝ) + 6) ≤
      higmanExponent m := by
    unfold higmanExponent
    linarith only [hlog, hzero, hs']
  have hpos : (0 : ℝ) < chiefFactorEnvelope n := by exact_mod_cast chiefFactorEnvelope_pos hn
  have hreal : (2 : ℝ) ^ (s + 2 * m + 6) * chiefFactorEnvelope n ≤ (g (2 ^ m) : ℝ) := by
    calc
      _ = (2 : ℝ) ^ ((s + 2 * m + 6 : ℕ) : ℝ) *
            (2 : ℝ) ^ Real.logb 2 (chiefFactorEnvelope n) := by
              rw [Real.rpow_natCast, Real.rpow_logb (by norm_num) (by norm_num) hpos]
      _ = (2 : ℝ) ^ (Real.logb 2 (chiefFactorEnvelope n) + (s + 2 * (m : ℝ) + 6)) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            push_cast
            ring
      _ ≤ (2 : ℝ) ^ higmanExponent m := Real.rpow_le_rpow_of_exponent_le (by norm_num) htotal
      _ ≤ _ := higman_lower_bound (by omega)
  exact_mod_cast hreal

/-- The weighted sum allows an excess of s bits in the census at each terminal divisor. -/
theorem mul_sum_binary_light_radical_quotient_in_le_of_terminal_excess
    {m s : ℕ} (hm : 256 ≤ m) (hs : 135 * s + 240 * m ^ 2 + 240 * m + 1080 ≤ m ^ 3)
    (P : FiniteGrp.{0} → Prop)
    (hP : ∀ E F : FiniteGrp.{0}, (E ≃* F) → (P E ↔ P F))
    (hroot : ∀ n, 0 < n → n < 2 ^ m → 17 ≤ oddPart n → 7 * n.factorization 2 ≤ 5 * m →
      ∀ d ∈ n.divisors, gWith (fun E => solvableRadical E = ⊥ ∧ P E) d ≤
        2 ^ s * chiefFactorEnvelope d) :
    64 * (∑ n ∈ Ico 1 (2 ^ m) with 17 ≤ oddPart n ∧ 7 * n.factorization 2 ≤ 5 * m,
      gWith (HasSolvableRadicalQuotientIn P) n) ≤ g (2 ^ m) := by
  classical
  let S := (Ico 1 (2 ^ m)).filter fun n => 17 ≤ oddPart n ∧ 7 * n.factorization 2 ≤ 5 * m
  let f := gWith (HasSolvableRadicalQuotientIn P)
  have hcard : S.card ≤ 2 ^ m :=
    (card_filter_le _ _).trans (by rw [Nat.card_Ico]; exact Nat.sub_le _ _)
  apply Nat.le_of_mul_le_mul_left (c := 2 ^ m) _ (Nat.two_pow_pos m)
  calc
    _ = ∑ n ∈ S, 64 * 2 ^ m * f n := by rw [← mul_sum]; ring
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
        _ ≤ 64 * 2 ^ m * (n * (2 ^ s * chiefFactorEnvelope n)) := Nat.mul_le_mul_left _ hcount
        _ ≤ 64 * 2 ^ m * (2 ^ m * (2 ^ s * chiefFactorEnvelope n)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hnm.le)
        _ = 2 ^ (s + 2 * m + 6) * chiefFactorEnvelope n := by
          rw [show s + 2 * m + 6 = s + m + m + 6 by omega, pow_add, pow_add, pow_add]
          norm_num
          ring
        _ ≤ _ := hbudget
    _ = S.card * g (2 ^ m) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hcard

/-- Each target in a finite catalogue contributes at most its padded generator tuple count. -/
theorem gWith_le_sum_target_tuples_of_catalogue {d : ℕ}
    {P : FiniteGrp.{0} → Prop} {I : Type} [Fintype I] (A : I → FiniteGrp.{0})
    (hcover : ∀ G : FiniteGrp.{0}, Nat.card G = d → P G →
      ∃ i, ∃ f : G →* A i, Function.Injective f) :
    gWith P d ≤ ∑ i, Nat.card (A i) ^ d.primeFactorsList.length := by
  classical
  let Q (i : I) (G : FiniteGrp.{0}) :=
    (∃ f : G →* A i, Function.Injective f) ∧ Group.rank G ≤ d.primeFactorsList.length
  calc
    _ ≤ ∑ i, gWith (Q i) d := by
      apply Higman.gWith_le_sum_of_order_cover Q
      intro G hG hP
      obtain ⟨i, hf⟩ := hcover G hG hP
      exact ⟨i, hf, by simpa only [← hG] using rank_le_prime_factor_length G⟩
    _ ≤ _ := sum_le_sum fun i _ => gWith_of_embeds_rank_le (A i) d d.primeFactorsList.length

/-- At most d^28 targets of order at most d² fit the binary-light allowance. -/
theorem mul_sum_binary_light_radical_quotient_in_le_of_catalogue {m : ℕ} (hm : 256 ≤ m)
    (P : FiniteGrp.{0} → Prop) (hP : ∀ E F : FiniteGrp.{0}, (E ≃* F) → (P E ↔ P F))
    (I : ℕ → Type) [∀ d, Fintype (I d)] (A : (d : ℕ) → I d → FiniteGrp.{0})
    (hcard : ∀ d, 0 < d → Fintype.card (I d) ≤ d ^ 28)
    (horder : ∀ d i, Nat.card (A d i) ≤ d ^ 2)
    (hcover : ∀ d, ∀ G : FiniteGrp.{0}, Nat.card G = d → solvableRadical G = ⊥ → P G →
      ∃ i, ∃ f : G →* A d i, Function.Injective f) :
    64 * (∑ n ∈ Ico 1 (2 ^ m) with 17 ≤ oddPart n ∧ 7 * n.factorization 2 ≤ 5 * m,
      gWith (HasSolvableRadicalQuotientIn P) n) ≤ g (2 ^ m) := by
  classical
  have hs : 135 * (28 * m) + 240 * m ^ 2 + 240 * m + 1080 ≤ m ^ 3 := by
    nlinarith only [Nat.mul_le_mul_right (m ^ 2) hm, Nat.mul_le_mul_right m hm, hm]
  apply mul_sum_binary_light_radical_quotient_in_le_of_terminal_excess hm hs P hP
  intro n hn hnm _ _ d hd
  have hdvd := Nat.dvd_of_mem_divisors hd
  have hd0 := Nat.pos_of_dvd_of_pos hdvd hn
  have hdle := (Nat.le_of_dvd hn hdvd).trans hnm.le
  have hw : 0 < chiefFactorWeight d := Finset.prod_pos fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have hen : d ^ (2 * d.primeFactorsList.length) ≤ chiefFactorEnvelope d := by
    unfold chiefFactorEnvelope
    simpa only [Nat.mul_one] using (Nat.mul_le_mul_left (d ^ (2 * d.primeFactorsList.length)) hw)
  have htargets : Fintype.card (I d) ≤ 2 ^ (28 * m) := by
    calc
      _ ≤ d ^ 28 := hcard d hd0
      _ ≤ (2 ^ m) ^ 28 := Nat.pow_le_pow_left hdle 28
      _ = _ := by rw [← pow_mul, Nat.mul_comm m 28]
  calc
    _ ≤ ∑ i, Nat.card (A d i) ^ d.primeFactorsList.length :=
      gWith_le_sum_target_tuples_of_catalogue (A d) fun G hG h => hcover d G hG h.1 h.2
    _ ≤ ∑ _ : I d, (d ^ 2) ^ d.primeFactorsList.length :=
      sum_le_sum fun i _ => Nat.pow_le_pow_left (horder d i) _
    _ = Fintype.card (I d) * d ^ (2 * d.primeFactorsList.length) := by
      simp [pow_mul]
    _ ≤ _ := Nat.mul_le_mul htargets hen

end Erdos1160
