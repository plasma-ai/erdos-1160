module

public import Erdos1160.FourTimesOddPointwise

import all Erdos1160.FourPrimeFactorSimpleOrders
import Erdos1160.HigmanBound
import Erdos1160.OrderEight
import Erdos1160.OrderTwelve
import Erdos1160.PointwiseEleven
import Erdos1160.PrimeCofactor
import Erdos1160.SmallValues
import Erdos1160.TwoGroupExtremeRanks
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-! # Pointwise comparisons for restricted prime factorizations -/

@[expose] public section

namespace Erdos1160

private theorem g_prime_mul_le_of_cofactor_lt {p b : ℕ} (hp : p.Prime) (hb : 0 < b) (hbp : b < p) :
    g (p * b) ≤ b * g b := by
  have hcop : p.Coprime b := hp.coprime_iff_not_dvd.mpr fun hd =>
    (Nat.not_le_of_lt hbp) (Nat.le_of_dvd hb hd)
  apply g_prime_mul_le_of_unique_sylow_count hp hcop
  intro d hd hmod
  have hdp : d < p := (Nat.le_of_dvd hb hd).trans_lt hbp
  change d % p = 1 % p at hmod
  rwa [Nat.mod_eq_of_lt hdp, Nat.mod_eq_of_lt hp.one_lt] at hmod

/-- Every positive order with at most four prime factors, counted with
multiplicity, satisfies the pointwise comparison at every containing cutoff. -/
theorem g_le_g_two_pow_of_primeFactorsList_length_le_four {n m : ℕ}
    (hn : 0 < n) (hnm : n ≤ 2 ^ m) (hfactor : n.primeFactorsList.length ≤ 4) :
    g n ≤ g (2 ^ m) := by
  by_cases hm : m ≤ 11
  · exact pointwise_le_eleven hn hnm hm
  by_cases hdiv : 8 ∣ n ∨ 12 ∣ n
  · obtain ⟨b, hb, ⟨q, rfl⟩⟩ : ∃ b, (b = 8 ∨ b = 12) ∧ b ∣ n := by
      rcases hdiv with h8 | h12
      · exact ⟨8, Or.inl rfl, h8⟩
      · exact ⟨12, Or.inr rfl, h12⟩
    have hbpos : 0 < b := by omega
    have hb12 : b ≤ 12 := by omega
    have hqpos : 0 < q := Nat.pos_of_ne_zero fun hz => by simp [hz] at hn
    by_cases hq12 : q ≤ 12
    · have hsmall : b * q ≤ 2 ^ 11 :=
        (Nat.mul_le_mul hb12 hq12).trans (by decide)
      exact (pointwise_le_eleven hn hsmall le_rfl).trans (g_pow_mono (by omega))
    have hbcount : b.primeFactorsList.length = 3 := by
      rcases hb with rfl | rfl <;> decide +kernel
    have hlen := (Nat.perm_primeFactorsList_mul hbpos.ne' hqpos.ne').length_eq
    rw [List.length_append, hbcount] at hlen
    have hp : q.Prime :=
      (one_or_prime_of_factor_length_le_one hqpos (by omega)).resolve_left (by omega)
    have hsmall : b * g b ≤ 84 := by
      rcases hb with rfl | rfl
      · exact (Nat.mul_le_mul_left _ g_eight_le_five).trans (by decide)
      · exact Nat.mul_le_mul_left _ g_twelve_le_seven
    calc
      g (b * q) = g (q * b) := by rw [Nat.mul_comm]
      _ ≤ b * g b := g_prime_mul_le_of_cofactor_lt hp hbpos (by omega)
      _ ≤ 84 := hsmall
      _ ≤ Higman.higmanLowerBoundEval 12 := by decide +kernel
      _ ≤ g (2 ^ 12) := Higman.higmanLowerBoundEval_le 12
      _ ≤ g (2 ^ m) := g_pow_mono (by omega)
  · exact g_le_g_two_pow_of_not_eight_or_twelve_dvd
      (fun h => hdiv (Or.inl h)) (fun h => hdiv (Or.inr h)) hnm

private theorem dyadic_cofactor_budget {a m : ℕ} (ha : 2 * a ≤ m + 1) (hm : 12 ≤ m) :
    2 ^ a * g (2 ^ a) ≤ g (2 ^ m) := by
  have haR : (a : ℝ) ≤ ((m : ℝ) + 1) / 2 := by
    have h : (2 : ℝ) * a ≤ m + 1 := by exact_mod_cast ha
    linarith only [h]
  have hcube := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) a) haR 3
  have hdiv : ((a ^ 3 / 8 : ℕ) : ℝ) * 8 ≤ (a : ℝ) ^ 3 := by
    exact_mod_cast Nat.div_mul_le_self (a ^ 3) 8
  have hcost : ((a ^ 3 / 8 + 4 * a : ℕ) : ℝ) ≤ ((m : ℝ) + 1) ^ 3 / 64 + 2 * (m + 1) := by
    push_cast only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    nlinarith only [haR, hcube, hdiv]
  have hfit : ((m : ℝ) + 1) ^ 3 / 64 + 2 * (m + 1) ≤ higmanExponent m := by
    have hmR : (12 : ℝ) ≤ m := by exact_mod_cast hm
    have hsq := sq_nonneg ((m : ℝ) - 12)
    have hcu := mul_nonneg (sub_nonneg.mpr hmR) hsq
    unfold higmanExponent
    nlinarith only [hmR, hsq, hcu]
  have hbudget : (2 : ℝ) ^ (a ^ 3 / 8 + 4 * a : ℕ) ≤ (g (2 ^ m) : ℝ) := by
    rw [← Real.rpow_natCast]
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (hcost.trans hfit)).trans
      (higman_lower_bound (by omega))
  calc
    2 ^ a * g (2 ^ a) ≤ 2 ^ a * 2 ^ (a ^ 3 / 8 + 3 * a) :=
      Nat.mul_le_mul_left _ (g_two_pow_le_rank_cubic a)
    _ = 2 ^ (a ^ 3 / 8 + 4 * a) := by rw [← pow_add]; congr 1; omega
    _ ≤ g (2 ^ m) := by exact_mod_cast hbudget

/-- A prime larger than its cofactor preserves the pointwise comparison
once the cofactor satisfies the comparison at its first dyadic cutoff. -/
theorem g_prime_mul_le_g_two_pow_of_cofactor_pointwise {p b m : ℕ}
    (hp : p.Prime) (hbp : b < p) (hnm : p * b ≤ 2 ^ m)
    (hcofactor : g b ≤ g (2 ^ Nat.clog 2 b)) : g (p * b) ≤ g (2 ^ m) := by
  by_cases hb : b = 0
  · rw [hb, mul_zero, g_zero]
    exact Nat.zero_le _
  have hbpos : 0 < b := Nat.pos_of_ne_zero hb
  by_cases hm : m ≤ 11
  · exact pointwise_le_eleven (Nat.mul_pos hp.pos hbpos) hnm hm
  let a := Nat.clog 2 b
  have hpow : b ≤ 2 ^ a := Nat.le_pow_clog (by decide) b
  have ha : 2 * a ≤ m + 1 := by
    by_cases h : a = 0
    · simp [h]
    have hlt : 2 ^ (a - 1) < b :=
      Nat.pow_lt_of_lt_clog (show a - 1 < Nat.clog 2 b by change a - 1 < a; omega)
    have hpowlt : 2 ^ ((a - 1) + (a - 1)) < 2 ^ m := by
      rw [pow_add]
      exact ((Nat.mul_lt_mul_of_pos_left hlt (Nat.two_pow_pos _)).trans_le
        (Nat.mul_le_mul_right b (hlt.trans hbp).le)).trans_le hnm
    have hlt' := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpowlt
    omega
  exact (g_prime_mul_le_of_cofactor_lt hp hbpos hbp).trans
    ((Nat.mul_le_mul hpow hcofactor).trans (dyadic_cofactor_budget ha (by omega)))

/-- An order `2 ^ a * p` with prime `p > 2 ^ a` satisfies the pointwise
comparison at every containing dyadic cutoff. -/
theorem g_two_pow_mul_prime_le_g_two_pow_of_two_pow_lt {a p m : ℕ}
    (hp : p.Prime) (hlarge : 2 ^ a < p) (hnm : 2 ^ a * p ≤ 2 ^ m) :
    g (2 ^ a * p) ≤ g (2 ^ m) := by
  rw [Nat.mul_comm]
  exact g_prime_mul_le_g_two_pow_of_cofactor_pointwise hp hlarge
    ((Nat.mul_comm _ _).trans_le hnm) (by rw [Nat.clog_pow 2 a (by decide)])

end Erdos1160

/-- info: 'Erdos1160.g_le_g_two_pow_of_primeFactorsList_length_le_four' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_le_g_two_pow_of_primeFactorsList_length_le_four

/-- info: 'Erdos1160.g_two_pow_mul_prime_le_g_two_pow_of_two_pow_lt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_two_pow_mul_prime_le_g_two_pow_of_two_pow_lt

/-- info: 'Erdos1160.g_prime_mul_le_g_two_pow_of_cofactor_pointwise' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_prime_mul_le_g_two_pow_of_cofactor_pointwise
