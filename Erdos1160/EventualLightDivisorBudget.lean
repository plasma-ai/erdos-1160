module

public import Erdos1160.CombinedSocleRemainder
import all Erdos1160.TerminalExcess
import all Erdos1160.LowCostSocleRemainder
import Mathlib.Tactic.Ring

/-! # Divisor pairing leaves uniform slack in the binary-light terminal bound -/

@[expose] public section

open Filter Finset

namespace Erdos1160

theorem card_divisors_le_twice_of_lt_square {n t : ℕ} (hn : 0 < n) (ht : n < t * t) :
    n.divisors.card ≤ 2 * t := by
  classical
  let s := range t
  have hc : n.divisors ⊆ s ∪ s.image (n / ·) := by
    intro d hd
    by_cases h : d < t
    · exact mem_union_left _ (mem_range.mpr h)
    · have hd0 := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) hn
      have hdiv : n / d < t := (Nat.div_lt_iff_lt_mul hd0).mpr
        (ht.trans_le (Nat.mul_le_mul_left t (Nat.le_of_not_gt h)))
      exact mem_union_right _ (mem_image.mpr ⟨_, mem_range.mpr hdiv, Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hn.ne'⟩)
  calc
    _ ≤ _ := card_le_card hc
    _ ≤ s.card + (s.image (n / ·)).card := card_union_le _ _
    _ ≤ s.card + s.card := Nat.add_le_add_left card_image_le _
    _ = _ := by simp [s, two_mul]

/-- Pairing complementary divisors gives a pointwise budget for the actual radical quotient. -/
theorem mul_sum_light_radical_quotients_le {P : FiniteGrp.{0} → Prop} {m L : ℕ} (hm : 256 ≤ m)
    (hL : L ≤ 2^(m/4+6)) (hP : ∀ E F : FiniteGrp.{0}, (E ≃* F) → (P E ↔ P F))
    (hroot : ∀ n, 0 < n → n < 2 ^ m → 17 ≤ oddPart n → 7 * n.factorization 2 ≤ 5 * m →
      ∀ d ∈ n.divisors, gWith (fun E => solvableRadical E = ⊥ ∧ P E) d ≤
        2 ^ (binaryLightSocleBits m + m / 4) * chiefFactorEnvelope d) :
    L * (∑ n ∈ Ico 1 (2 ^ m) with 17 ≤ oddPart n ∧ 7 * n.factorization 2 ≤ 5 * m,
      gWith (HasSolvableRadicalQuotientIn P) n) ≤ g (2 ^ m) := by
  classical
  let S := (Ico 1 (2 ^ m)).filter fun n => 17 ≤ oddPart n ∧ 7 * n.factorization 2 ≤ 5 * m
  let f := gWith (HasSolvableRadicalQuotientIn P)
  let b := binaryLightSocleBits m + m / 4
  have hcard : S.card ≤ 2 ^ m :=
    (card_filter_le _ _).trans (by rw [Nat.card_Ico]; exact Nat.sub_le _ _)
  apply Nat.le_of_mul_le_mul_left (c := 2 ^ m) _ (Nat.two_pow_pos m)
  calc
    _ = ∑ n ∈ S, L * 2 ^ m * f n := by rw [← mul_sum]; ring
    _ ≤ ∑ _ ∈ S, g (2 ^ m) := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨hn', hodd, ha⟩ := mem_filter.mp hn
      obtain ⟨hn0, hnm⟩ := mem_Ico.mp hn'
      have hnpos : 0 < n := by omega
      have hdiv := gWith_radical_quotient_in_le_sum_chiefFactorEnvelope P hP
        (fun d => 2 ^ b * chiefFactorEnvelope d) n hnpos (hroot n hnpos hnm hodd ha)
      have hterms : f n ≤ n.divisors.card * (2 ^ b * chiefFactorEnvelope n) := by
        calc
          _ ≤ ∑ d ∈ n.divisors, 2 ^ b * chiefFactorEnvelope d * chiefFactorEnvelope n / chiefFactorEnvelope d := hdiv
          _ = ∑ _ ∈ n.divisors, 2 ^ b * chiefFactorEnvelope n := by
            refine sum_congr rfl fun d hd => ?_
            rw [mul_right_comm, Nat.mul_div_cancel _ (chiefFactorEnvelope_pos (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) hnpos))]
          _ = _ := by simp
      have hd : n.divisors.card ≤ 2 ^ (m / 2 + 2) := by
        have hsq : 2 ^ m ≤ 2 ^ (m / 2 + 1) * 2 ^ (m / 2 + 1) := by
          rw [← pow_add]
          exact Nat.pow_le_pow_right (by decide) (by omega)
        exact (card_divisors_le_twice_of_lt_square hnpos (hnm.trans_le hsq)).trans_eq (by ring)
      have hq := odd_oddPart hnpos.ne'
      have hlt : 2 ^ n.factorization 2 * oddPart n < 2 ^ m := by rwa [two_pow_mul_oddPart]
      have hlog := chiefFactorEnvelope_log_le_of_lt_two_pow hq hlt
      rw [two_pow_mul_oddPart] at hlog
      have hbudget := chiefFactorEnvelope_terminal_excess_le hm ha hnpos (binaryLightSocleBits_budget hm) (by linarith only [hlog])
      calc
        _ ≤ (2 ^ (m/4+6) * 2 ^ m) * (2 ^ (m / 2 + 2) * (2 ^ b * chiefFactorEnvelope n)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ hL) (hterms.trans (Nat.mul_le_mul_right _ hd))
        _ = 2 ^ (m/4+6 + m + (m / 2 + 2) + b) * chiefFactorEnvelope n := by
          simp only [pow_add]
          ring
        _ ≤ _ := (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2)
          (show m/4+6 + m + (m / 2 + 2) + b ≤ binaryLightSocleBits m + 2 + 2 * m + 6 by dsimp [b]; omega))).trans hbudget
    _ = S.card * g (2 ^ m) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hcard

/-- The paired divisors pay for a fixed multiple of each census, with a further quarter of the height in bits. -/
theorem eventually_mul_sum_light_radical_quotients_le {P : ℕ → FiniteGrp.{0} → Prop}
    (hP : ∀ m, ∀ E F : FiniteGrp.{0}, (E ≃* F) → (P m E ↔ P m F))
    (hroot : ∀ᶠ m : ℕ in atTop, ∀ n, 0 < n → n < 2 ^ m → 17 ≤ oddPart n → 7 * n.factorization 2 ≤ 5 * m →
      ∀ d ∈ n.divisors, gWith (fun E => solvableRadical E = ⊥ ∧ P m E) d ≤
        2 ^ (binaryLightSocleBits m + m / 4) * chiefFactorEnvelope d) (L : ℕ) :
    ∀ᶠ m : ℕ in atTop, L * (∑ n ∈ Ico 1 (2 ^ m) with 17 ≤ oddPart n ∧ 7 * n.factorization 2 ≤ 5 * m,
      gWith (HasSolvableRadicalQuotientIn (P m)) n) ≤ g (2 ^ m) := by
  filter_upwards [hroot, eventually_ge_atTop 256, eventually_ge_atTop (4 * L + 8)] with m hroot hm hL
  apply mul_sum_light_radical_quotients_le hm _ (hP m) hroot
  exact (Nat.lt_two_pow_self (n := L)).le.trans (Nat.pow_le_pow_right Nat.two_pos (by omega))

end Erdos1160
