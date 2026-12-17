module

public import Erdos1160.BinaryLightChiefFactorTail

import all Erdos1160.ChiefFactorEnvelopeArithmetic
import Erdos1160.External.Burnside.Burnside
import Erdos1160.OddOrderPointwise
import Mathlib.Data.Nat.Log

/-!
# Earlier pointwise comparisons in the binary-light range
-/

@[expose] public section

open Finset

namespace Erdos1160

private noncomputable def chiefPolynomial (m a : ℝ) : ℝ :=
  a ^ 3 / 6 + (m - a) ^ 3 / 15 + 4 * m ^ 2 / 3 + 2 * a * m / 3

private theorem chiefPolynomial_add_order_charge_le {m a : ℕ} (hm : 215 ≤ m)
    (ha : 7 * a ≤ 5 * m) (hrange : 241 ≤ m ∨ 0 < a) :
    chiefPolynomial m a + (m : ℝ) + 6 ≤ higmanExponent m := by
  have hmR : (215 : ℝ) ≤ m := by exact_mod_cast hm
  have haR : (a : ℝ) ≤ 5 * m / 7 := by
    have h : (7 : ℝ) * a ≤ 5 * m := by exact_mod_cast ha
    linarith only [h]
  rcases hrange with h241 | ha₀
  · have h241R : (241 : ℝ) ≤ m := by exact_mod_cast h241
    have hzero := chiefFactorPolynomial_le_at_zero_of_wide (m := m) (a := a)
      (by linarith only [h241R]) (Nat.cast_nonneg _) haR
    unfold chiefPolynomial higmanExponent
    nlinarith only [hzero, h241R, mul_nonneg (sq_nonneg (m : ℝ)) (sub_nonneg.mpr h241R),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sub_nonneg.mpr h241R)]
  have ha₁ : (1 : ℝ) ≤ a := by exact_mod_cast ha₀
  let b : ℝ := 5 * m / 7
  let J : ℝ := higmanExponent m - m - 6
  have hone : chiefPolynomial m 1 ≤ J := by
    dsimp [J, chiefPolynomial, higmanExponent]
    nlinarith only [hmR, mul_nonneg (sq_nonneg (m : ℝ)) (sub_nonneg.mpr hmR),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sub_nonneg.mpr hmR)]
  have hb : chiefPolynomial m b ≤ J := by
    dsimp [b, J, chiefPolynomial, higmanExponent]
    nlinarith only [hmR, mul_nonneg (sq_nonneg (m : ℝ)) (sub_nonneg.mpr hmR),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sub_nonneg.mpr hmR)]
  have hb₁ : 0 < b - 1 := by dsimp [b]; linarith only [hmR]
  have hchord := mul_nonneg hb₁.le
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr ha₁) (sub_nonneg.mpr haR))
      (show 0 ≤ ((a : ℝ) + 1 + b) / 10 + m / 5 by dsimp [b]; positivity))
  have hleft := mul_nonneg (sub_nonneg.mpr hone) (sub_nonneg.mpr haR)
  have hright := mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr ha₁)
  have hdiff : 0 ≤ (b - 1) * (J - chiefPolynomial m a) := by
    dsimp only [b, chiefPolynomial] at hchord hleft hright ⊢
    nlinarith only [hchord, hleft, hright]
  have h := sub_nonneg.mp (nonneg_of_mul_nonneg_right hdiff hb₁)
  dsimp only [J] at h
  linarith only [h]

/-- In the binary-light range the solvable count can absorb the order
summation cost from exponent 215 for even orders and 241 for all orders. -/
theorem weighted_solvable_count_le_of_binary_light {n m : ℕ} (hm : 215 ≤ m)
    (hn : 0 < n) (hnm : n < 2 ^ m) (ha : 7 * n.factorization 2 ≤ 5 * m)
    (hrange : 241 ≤ m ∨ Even n) :
    64 * 2 ^ m * gWith (fun G => Group.IsSolvable G) n ≤ g (2 ^ m) := by
  have hregion : 241 ≤ m ∨ 0 < n.factorization 2 := hrange.imp_right fun heven =>
    Nat.prime_two.factorization_pos_of_dvd hn.ne' (even_iff_two_dvd.mp heven)
  have hlt : 2 ^ n.factorization 2 * oddPart n < 2 ^ m := by rwa [two_pow_mul_oddPart]
  have hlog := chiefFactorEnvelope_log_le_of_lt_two_pow (odd_oddPart hn.ne') hlt
  rw [two_pow_mul_oddPart] at hlog
  have hpos : (0 : ℝ) < chiefFactorEnvelope n := by exact_mod_cast chiefFactorEnvelope_pos hn
  have hc := chiefPolynomial_add_order_charge_le hm ha hregion
  have hsum : Real.logb 2 (chiefFactorEnvelope n) + (m : ℝ) + 6 ≤ higmanExponent m := by
    unfold chiefPolynomial at hc
    linarith only [hlog, hc]
  have hreal : (2 : ℝ) ^ (m + 6 : ℕ) * chiefFactorEnvelope n ≤ g (2 ^ m) := by
    calc
      _ = (2 : ℝ) ^ (Real.logb 2 (chiefFactorEnvelope n) + (m : ℝ) + 6) := by
        have hE : (2 : ℝ) ^ Real.logb 2 (chiefFactorEnvelope n) = chiefFactorEnvelope n :=
          Real.rpow_logb (by norm_num) (by norm_num) hpos
        conv_lhs => rw [← Real.rpow_natCast, ← hE, ← Real.rpow_add (by norm_num)]
        push_cast
        congr 1
        ring
      _ ≤ _ := (Real.rpow_le_rpow_of_exponent_le (by norm_num) hsum).trans
        (higman_lower_bound (by omega))
  have hbudget : 2 ^ (m + 6) * chiefFactorEnvelope n ≤ g (2 ^ m) := by exact_mod_cast hreal
  rw [pow_add, mul_comm (2 ^ m)] at hbudget
  exact (Nat.mul_le_mul_left _ (gWith_solvable_le_chiefFactorEnvelope n hn)).trans hbudget

open Classical in
/-- For exponents 215 through 240, the binary-light even orders use at most
one sixty-fourth of the dyadic count for their solvable classes. From 241,
the sum also includes odd orders. -/
theorem mul_sum_binary_light_solvable_le_from_215 {m : ℕ} (hm : 215 ≤ m) :
    64 * (∑ n ∈ Ico 1 (2 ^ m) with 7 * n.factorization 2 ≤ 5 * m ∧ (241 ≤ m ∨ Even n),
      gWith (fun G => Group.IsSolvable G) n) ≤ g (2 ^ m) := by
  let S := (Ico 1 (2 ^ m)).filter fun n => 7 * n.factorization 2 ≤ 5 * m ∧ (241 ≤ m ∨ Even n)
  have hcard : S.card ≤ 2 ^ m :=
    (card_filter_le _ _).trans (by rw [Nat.card_Ico]; exact Nat.sub_le _ _)
  apply Nat.le_of_mul_le_mul_left (c := 2 ^ m) _ (Nat.two_pow_pos m)
  calc
    _ = ∑ n ∈ S, 64 * 2 ^ m * gWith (fun G => Group.IsSolvable G) n := by
      rw [← mul_sum]
      ring
    _ ≤ ∑ _n ∈ S, g (2 ^ m) := by
      apply sum_le_sum
      intro n hn
      obtain ⟨hn, ha, hrange⟩ := mem_filter.mp hn
      obtain ⟨hn, hnm⟩ := mem_Ico.mp hn
      exact weighted_solvable_count_le_of_binary_light hm hn hnm ha hrange
    _ = S.card * g (2 ^ m) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hcard

/-- From exponent 215, every binary-light order whose odd part is a prime
power satisfies the pointwise comparison. -/
theorem g_le_g_two_pow_of_binary_light_prime_power_oddPart {n m p e : ℕ}
    (hm : 215 ≤ m) (hn : 0 < n) (hnm : n ≤ 2 ^ m)
    (ha : 7 * n.factorization 2 ≤ 5 * m) (hp : p.Prime) (hodd : oddPart n = p ^ e) :
    g n ≤ g (2 ^ m) := by
  rcases hnm.lt_or_eq with hlt | rfl
  · rcases Nat.even_or_odd n with heven | hnodd
    · let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      let : Fact p.Prime := ⟨hp⟩
      have hshape : 2 ^ n.factorization 2 * p ^ e = n := hodd ▸ two_pow_mul_oddPart n
      have hall : g n = gWith (fun G => Group.IsSolvable G) n := by
        unfold g gWith
        congr 2
        ext G
        exact ⟨fun hG => ⟨hG, burnside_solvable (hG.trans hshape.symm)⟩, And.left⟩
      rw [hall]
      exact (Nat.le_mul_of_pos_left _ (by positivity)).trans
        (weighted_solvable_count_le_of_binary_light hm hn hlt ha (Or.inr heven))
    · exact g_odd_le_g_two_pow_of_twentySeven_le hnodd hnm (by omega)
  · exact le_rfl

/-- The preceding bound applies at the first dyadic endpoint whenever
the binary exponent satisfies the same relative cutoff there. -/
theorem g_two_pow_mul_prime_power_le_at_first_dyadic_of_binary_light {a p e : ℕ}
    (hp : p.Prime) (hp₂ : p ≠ 2) (hm : 215 ≤ a + Nat.clog 2 (p ^ e))
    (ha : 7 * a ≤ 5 * (a + Nat.clog 2 (p ^ e))) :
    g (2 ^ a * p ^ e) ≤ g (2 ^ (a + Nat.clog 2 (p ^ e))) := by
  have hq := (hp.odd_of_ne_two hp₂).pow (n := e)
  have hfactor : (2 ^ a * p ^ e).factorization 2 = a := by
    rw [Nat.factorization_mul (by positivity) hq.pos.ne', Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd hq.not_two_dvd_nat, add_zero]
  have hodd : oddPart (2 ^ a * p ^ e) = p ^ e := by
    rw [oddPart, Nat.ordCompl_pow_mul_of_not_dvd _ Nat.prime_two hq.not_two_dvd_nat]
  have hnm : 2 ^ a * p ^ e ≤ 2 ^ (a + Nat.clog 2 (p ^ e)) := by
    rw [pow_add]
    exact Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide) _)
  apply g_le_g_two_pow_of_binary_light_prime_power_oddPart hm (Nat.mul_pos (Nat.two_pow_pos _) hq.pos) hnm _ hp hodd
  simpa only [hfactor] using ha

end Erdos1160

/-- info: 'Erdos1160.mul_sum_binary_light_solvable_le_from_215' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_sum_binary_light_solvable_le_from_215

/-- info: 'Erdos1160.g_two_pow_mul_prime_power_le_at_first_dyadic_of_binary_light' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_two_pow_mul_prime_power_le_at_first_dyadic_of_binary_light
