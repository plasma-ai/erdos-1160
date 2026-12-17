module

public import Erdos1160.HigmanBound
public import Erdos1160.SolvableChiefFactorRecurrence
import Erdos1160.External.Burnside.Burnside
import Erdos1160.BinaryLightPrimePowerPointwise
import all Erdos1160.ChiefFactorLogBound
import all Erdos1160.OddOrderChiefEnvelope
import all Erdos1160.OddMixedPointwiseMiddle
import Erdos1160.OddParts

/-!
# A chief-factor budget at binary valuation two

The partial products of removed prime factors bound the successive quotient
orders. At most two of those prime factors are binary.
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace Erdos1160

private def chiefQuotientDenominator (a i : ℕ) : ℕ :=
  2 ^ min a i * 3 ^ (i - a)

private theorem chiefQuotientDenominator_mono (a : ℕ) :
    Monotone (chiefQuotientDenominator a) := by
  intro i j hij
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (min_le_min_left _ hij))
    (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right hij _))

private theorem chiefQuotientDenominator_succ_le (a i : ℕ) :
    chiefQuotientDenominator a (i + 1) ≤ 3 * chiefQuotientDenominator a i := by
  by_cases h : a ≤ i
  · simp only [chiefQuotientDenominator, min_eq_left h, min_eq_left (show a ≤ i + 1 by omega),
      show i + 1 - a = (i - a) + 1 by omega, pow_succ']
    rw [← mul_assoc, mul_comm (2 ^ a), mul_assoc]
  · have hia : i < a := by omega
    simp only [chiefQuotientDenominator, min_eq_right hia.le,
      min_eq_right (show i + 1 ≤ a by omega), show i + 1 - a = 0 by omega,
      show i - a = 0 by omega, pow_zero, mul_one, pow_succ']
    exact Nat.mul_le_mul_right _ (by decide)

private theorem chiefQuotientDenominator_add_binary (a i r : ℕ) :
    chiefQuotientDenominator (a + r) (i + r) = 2 ^ r * chiefQuotientDenominator a i := by
  rw [chiefQuotientDenominator, min_add_add_right, pow_add, Nat.add_sub_add_right,
    chiefQuotientDenominator, mul_comm (2 ^ min a i), mul_assoc]

private theorem chiefQuotientDenominator_le {n i : ℕ} (hn : n ≠ 0)
    (hi : i ≤ n.primeFactorsList.length) :
    chiefQuotientDenominator (n.factorization 2) i ≤ n := by
  let a := n.factorization 2
  let q := oddPart n
  have he : 2 ^ a * q = n := two_pow_mul_oddPart n
  have ho := odd_oddPart hn
  have hlength := (Nat.perm_primeFactorsList_mul (pow_ne_zero a (by decide : (2 : ℕ) ≠ 0)) ho.pos.ne').length_eq
  rw [he, List.length_append, Nat.prime_two.primeFactorsList_pow, List.length_replicate] at hlength
  have hthree := three_pow_prime_multiplicity_le ho
  refine (chiefQuotientDenominator_mono a hi).trans ?_
  calc
    _ = 2 ^ a * 3 ^ q.primeFactorsList.length := by
      rw [chiefQuotientDenominator, hlength, min_eq_left (Nat.le_add_right ..),
        Nat.add_sub_cancel_left]
    _ ≤ 2 ^ a * q := Nat.mul_le_mul_left _ hthree
    _ = n := he

private def chiefQuotientProduct (n k : ℕ) : ℕ :=
  ∏ i ∈ range k, n / chiefQuotientDenominator (n.factorization 2) (i + 1)

private theorem chiefQuotientProduct_step {n q p r : ℕ} (hp : p.Prime) (hr : 0 < r)
    (hq : q ≠ 0) (hprod : p ^ r * q = n)
    (hk : q.primeFactorsList.length + 1 ≤ n.primeFactorsList.length) :
    q * chiefQuotientProduct q q.primeFactorsList.length ≤
      chiefQuotientProduct n n.primeFactorsList.length := by
  let a := n.factorization 2
  let b := q.factorization 2
  have hden (i : ℕ) : chiefQuotientDenominator a (i + 1) ≤
      p ^ r * chiefQuotientDenominator b i := by
    by_cases hp₂ : p = 2
    · subst p
      have hab : a = b + r := by
        rw [show a = n.factorization 2 from rfl, ← hprod,
          Nat.factorization_mul (pow_ne_zero _ (by decide)) hq, Finsupp.add_apply,
          Nat.factorization_pow_self Nat.prime_two, add_comm]
      rw [hab, ← chiefQuotientDenominator_add_binary]
      exact chiefQuotientDenominator_mono _ (by omega)
    have hnot : ¬ 2 ∣ p ^ r := fun h =>
      hp₂ (((Nat.dvd_prime hp).mp (Nat.prime_two.dvd_of_dvd_pow h)).resolve_left (by decide)).symm
    have hab : a = b := by
      rw [show a = n.factorization 2 from rfl, ← hprod,
        Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hq, Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hnot, zero_add]
    have h₃ : 3 ≤ p ^ r := by
      have := hp.two_le
      exact (show 3 ≤ p by omega).trans (Nat.le_self_pow hr.ne' _)
    rw [hab]
    exact (chiefQuotientDenominator_succ_le _ _).trans (Nat.mul_le_mul_right _ h₃)
  have hn : n ≠ 0 := hprod ▸ mul_ne_zero (pow_ne_zero _ hp.ne_zero) hq
  let k := q.primeFactorsList.length
  have hquot (i : ℕ) : q / chiefQuotientDenominator b i ≤
      n / chiefQuotientDenominator a (i + 1) := by
    calc
      _ = (p ^ r * q) / (p ^ r * chiefQuotientDenominator b i) :=
        (Nat.mul_div_mul_left _ _ (pow_pos hp.pos _)).symm
      _ ≤ _ := hprod ▸ Nat.div_le_div_left (hden i) (by unfold chiefQuotientDenominator; positivity)
  calc
    _ ≤ (n / chiefQuotientDenominator a 1) *
        ∏ i ∈ range k, n / chiefQuotientDenominator a (i + 2) := by
      refine Nat.mul_le_mul ?_ (prod_le_prod fun i _ => hquot (i + 1))
      simpa [chiefQuotientDenominator] using hquot 0
    _ = chiefQuotientProduct n (k + 1) := by
      rw [chiefQuotientProduct, prod_range_succ', mul_comm]
    _ ≤ _ := prod_le_prod_of_subset_of_one_le (range_mono hk) (fun i hi _ =>
      Nat.div_pos (chiefQuotientDenominator_le hn (mem_range.mp hi))
        (by unfold chiefQuotientDenominator; positivity))

private theorem gWith_solvable_le_chief_quotient_product (n : ℕ) (hn : 0 < n) :
    gWith (fun G => Group.IsSolvable G) n ≤ n.primeFactorsList.length.factorial *
      chiefQuotientProduct n n.primeFactorsList.length * chiefFactorWeight n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn₁ : 1 < n
    · let k := n.primeFactorsList.length
      let D := n.divisors.filter IsPrimePow
      let B := (k - 1).factorial * chiefQuotientProduct n k * chiefFactorWeight n
      have hbranch (d : ℕ) (hd : d ∈ D) :
          gWith (fun Q => Group.IsSolvable Q) (n / d) *
            ((n / d) * d ^ ((n / d).factorization d.minFac + 1).choose 2) ≤ B := by
        obtain ⟨hdvd, hpow⟩ := mem_filter.mp hd
        have hdn := Nat.dvd_of_mem_divisors hdvd
        let q := n / d
        let p := d.minFac
        let r := d.factorization p
        have hprod : d * q = n := Nat.mul_div_cancel' hdn
        have hq : q ≠ 0 := by intro h; simp [h] at hprod; omega
        have hq_lt : q < n := Nat.div_lt_self hn (by have := hpow.ne_one; have := hpow.ne_zero; omega)
        have hp : p.Prime := Nat.minFac_prime hpow.ne_one
        have hr : 0 < r := hp.factorization_pos_of_dvd hpow.ne_zero (Nat.minFac_dvd d)
        have hpow' : p ^ r = d := hpow.minFac_pow_factorization_eq
        have hlength := (Nat.perm_primeFactorsList_mul hpow.ne_zero hq).length_eq
        rw [← hpow', hp.primeFactorsList_pow, List.length_append, List.length_replicate, hpow', hprod] at hlength
        have hk : q.primeFactorsList.length + 1 ≤ k := by dsimp [k]; omega
        have hfact : q.primeFactorsList.length.factorial ≤ (k - 1).factorial :=
          Nat.factorial_le (by omega)
        have hquot := chiefQuotientProduct_step hp hr hq (by rw [hpow']; exact hprod) hk
        have hweight := chiefFactorWeight_prime_pow_mul_le hp hr hq
        rw [pow_mul, hpow', hprod] at hweight
        calc
          _ ≤ (q.primeFactorsList.length.factorial * chiefQuotientProduct q q.primeFactorsList.length *
              chiefFactorWeight q) * (q * d ^ (q.factorization p + 1).choose 2) :=
            Nat.mul_le_mul_right _ (ih q hq_lt hq.pos)
          _ = q.primeFactorsList.length.factorial * (q * chiefQuotientProduct q q.primeFactorsList.length) *
              (d ^ (q.factorization p + 1).choose 2 * chiefFactorWeight q) := by ring
          _ ≤ B := Nat.mul_le_mul (Nat.mul_le_mul hfact hquot) hweight
      have hk : 0 < k := by
        by_contra! h
        have he : n.primeFactorsList = [] := List.length_eq_zero_iff.mp (by change k = 0; omega)
        have hprod := Nat.prod_primeFactorsList hn.ne'
        simp [he] at hprod
        omega
      have hfactorial : k * (k - 1).factorial = k.factorial := by
        conv_rhs => rw [← Nat.sub_add_cancel hk]
        rw [Nat.factorial_succ, Nat.sub_add_cancel hk]
      calc
        _ ≤ ∑ d ∈ D, gWith (fun Q => Group.IsSolvable Q) (n / d) *
            ((n / d) * d ^ ((n / d).factorization d.minFac + 1).choose 2) :=
          gWith_solvable_le_sum_chief_factors n hn₁
        _ ≤ ∑ _d ∈ D, B := sum_le_sum hbranch
        _ = D.card * B := by simp
        _ ≤ k * B := Nat.mul_le_mul_right _ (card_prime_power_divisors_le n)
        _ = _ := by simp only [B, ← mul_assoc, hfactorial]; rfl
    · have he : n = 1 := by omega
      subst n
      have h := g_eq_solvable_add_nonsolvable 1
      rw [g_one] at h
      simpa [chiefFactorWeight, chiefQuotientProduct] using
        (show gWith (fun G => Group.IsSolvable G) 1 ≤ 1 by omega)

private theorem sum_min_two (b : ℕ) :
    (∑ i ∈ range (b + 2), min 2 (i + 1)) = 2 * b + 3 := by
  induction b with
  | zero => decide
  | succ b ih =>
    rw [show b + 1 + 2 = (b + 2) + 1 by omega, sum_range_succ, ih,
      min_eq_left (show 2 ≤ b + 2 + 1 by omega)]
    omega

private theorem sum_sub_two (b : ℕ) :
    (∑ i ∈ range (b + 2), (i + 1 - 2)) = (b + 1).choose 2 := by
  induction b with
  | zero => decide
  | succ b ih =>
    rw [show b + 1 + 2 = (b + 2) + 1 by omega,
      sum_range_succ (fun i : ℕ => i + 1 - 2) (b + 2), ih,
      Nat.choose_succ_succ' (b + 1) 1, Nat.choose_one_right]
    norm_num only [Nat.reduceAdd]
    omega

private theorem chiefQuotientProduct_log_le {n b m : ℕ} (hn : 0 < n)
    (h₂ : n.factorization 2 = 2) (hb : n.primeFactorsList.length = b + 2)
    (hnm : n ≤ 2 ^ m) :
    Real.logb 2 (chiefQuotientProduct n (b + 2)) ≤
      ((b : ℝ) + 2) * m - (2 * (b : ℝ) + 3) - ((b + 1).choose 2 : ℝ) * oddOrderLogThreeLower := by
  have hnlog : Real.logb 2 n ≤ (m : ℝ) := by
    simpa only [div_one, Nat.cast_one] using
      logb_two_nat_le_of_pow_le (u := m) (v := 1) (by decide) hn (by simpa using hnm)
  have hpos (i : ℕ) (hi : i ∈ range (b + 2)) :
      0 < n / chiefQuotientDenominator (n.factorization 2) (i + 1) :=
    Nat.div_pos (chiefQuotientDenominator_le hn.ne' (hb ▸ mem_range.mp hi))
      (by unfold chiefQuotientDenominator; positivity)
  unfold chiefQuotientProduct
  rw [Nat.cast_prod, Real.logb_prod _ _ (fun i hi => Nat.cast_ne_zero.mpr (hpos i hi).ne')]
  calc
    _ ≤ ∑ i ∈ range (b + 2), ((m : ℝ) - (min 2 (i + 1) : ℕ) -
        ((i + 1 - 2 : ℕ) : ℝ) * oddOrderLogThreeLower) := by
      refine sum_le_sum fun i hi => ?_
      have hfloor : ((n / chiefQuotientDenominator (n.factorization 2) (i + 1) : ℕ) : ℝ) ≤
          (n : ℝ) / chiefQuotientDenominator (n.factorization 2) (i + 1) := Nat.cast_div_le
      refine (Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hpos i hi) hfloor).trans ?_
      rw [h₂, chiefQuotientDenominator, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
        Real.logb_div (by exact_mod_cast hn.ne') (by positivity), Real.logb_mul (by positivity) (by positivity),
        Real.logb_pow, Real.logb_pow, Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num), mul_one]
      have htri := mul_le_mul_of_nonneg_left oddOrderLogThreeLower_lt_logb.le
        (Nat.cast_nonneg (α := ℝ) (i + 1 - 2))
      norm_num only [Nat.cast_ofNat]
      linarith only [hnlog, htri]
    _ = _ := by
      rw [sum_sub_distrib, sum_sub_distrib, ← Finset.sum_mul, sum_const, card_range, nsmul_eq_mul,
        ← Nat.cast_sum, ← Nat.cast_sum, sum_min_two]
      have h := congrArg (fun x : ℕ => (x : ℝ)) (sum_sub_two b)
      rw [h]
      push_cast
      rfl

private def chiefValuationTwoBits (m b : ℕ) : ℚ :=
  Nat.clog 2 (b + 2).factorial + ((b : ℚ) + 2) * m - (2 * (b : ℚ) + 3) -
    ((b + 1).choose 2 : ℚ) * (84 / 53) + ((m : ℚ) - 2) ^ 3 / 15 + 7

set_option maxRecDepth 4000 in
set_option maxHeartbeats 5000000 in
private theorem chiefValuationTwoCertificate :
    ∀ (i : Fin 9) (b : Fin 44),
      let m := 57 + i.val
      3 * b.val ≤ 2 * (m - 2) →
      chiefValuationTwoBits m b.val ≤
        2 / 27 * (m : ℚ) ^ 3 - 4 / 9 * (m : ℚ) ^ 2 + 2 / 9 * m - 2 := by
  decide +kernel

private theorem chiefValuationTwoBits_le_higman {m b : ℕ} (hm : 57 ≤ m) (hm' : m < 215)
    (hb : 3 * b ≤ 2 * (m - 2)) :
    (chiefValuationTwoBits m b : ℝ) ≤ higmanExponent m := by
  by_cases h₆₆ : 66 ≤ m
  · have hfac : Nat.clog 2 (b + 2).factorial ≤ 8 * (b + 2) := by
      apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
      rw [pow_mul]
      exact (Nat.factorial_le_pow _).trans
        (Nat.pow_le_pow_left (by omega : b + 2 ≤ 2 ^ 8) _)
    have hfacR : (Nat.clog 2 (b + 2).factorial : ℝ) ≤ 8 * ((b : ℝ) + 2) := by
      exact_mod_cast hfac
    have htri := mul_le_mul_of_nonneg_left
      (by norm_num : (3 / 2 : ℝ) ≤ 84 / 53) (Nat.cast_nonneg (α := ℝ) ((b + 1).choose 2))
    rw [Nat.cast_choose_two, Nat.cast_add, Nat.cast_one] at htri
    have hwide : (chiefValuationTwoBits m b : ℝ) ≤
        ((m : ℝ) - 2) ^ 3 / 15 + ((m : ℝ) + 6) ^ 2 / 3 + 2 * ((m : ℝ) + 6) + 8 := by
      unfold chiefValuationTwoBits
      push_cast
      rw [Nat.cast_choose_two, Nat.cast_add, Nat.cast_one]
      nlinarith only [hfacR, htri, Nat.cast_nonneg (α := ℝ) b,
        sq_nonneg (2 * ((m : ℝ) + 6) - 3 * (b : ℝ))]
    refine hwide.trans ?_
    have hx : 0 ≤ (m : ℝ) - 66 := sub_nonneg.mpr (by exact_mod_cast h₆₆)
    have h :
        higmanExponent m -
          (((m : ℝ) - 2) ^ 3 / 15 + ((m : ℝ) + 6) ^ 2 / 3 + 2 * ((m : ℝ) + 6) + 8) =
        ((m : ℝ) - 66) ^ 3 / 135 + 49 / 45 * ((m : ℝ) - 66) ^ 2 +
          1816 / 45 * ((m : ℝ) - 66) + 82 / 5 := by
      unfold higmanExponent
      ring
    rw [← sub_nonneg, h]
    positivity
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hm
    have h := chiefValuationTwoCertificate ⟨i, by omega⟩ ⟨b, by omega⟩ hb
    have hR := (Rat.cast_le (K := ℝ)).mpr h
    simpa [higmanExponent] using hR

set_option maxHeartbeats 1000000 in
/-- At orders four times an odd integer, the solvable classes use at most
one sixty-fourth of the dyadic group count from exponent fifty-seven. -/
theorem mul_gWith_solvable_four_mul_le_g_two_pow {q m : ℕ} (hq : Odd q)
    (hqm : 4 * q ≤ 2 ^ m) (hm : 57 ≤ m) :
    64 * gWith (fun G => Group.IsSolvable G) (4 * q) ≤ g (2 ^ m) := by
  let n := 4 * q
  let b := q.primeFactorsList.length
  have hn : 0 < n := Nat.mul_pos (by decide) hq.pos
  have h₂ : n.factorization 2 = 2 := by
    change (2 ^ 2 * q).factorization 2 = 2
    rw [Nat.factorization_mul (by decide) hq.pos.ne', Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd hq.not_two_dvd_nat, add_zero]
  by_cases hm₂₁₅ : 215 ≤ m
  · have hlt : n < 2 ^ m := hqm.lt_of_ne fun h => by
      change n = 2 ^ m at h
      rw [h, Nat.factorization_pow_self Nat.prime_two] at h₂
      omega
    have heven : Even n := even_iff_two_dvd.mpr (by dsimp [n]; omega)
    have h := weighted_solvable_count_le_of_binary_light hm₂₁₅ hn hlt
      (by rw [h₂]; omega) (Or.inr heven)
    exact (Nat.mul_le_mul_right _
      (Nat.le_mul_of_pos_right 64 (Nat.two_pow_pos m))).trans h
  have hb : n.primeFactorsList.length = b + 2 := by
    have h := (Nat.perm_primeFactorsList_mul (by decide : (2 : ℕ) ^ 2 ≠ 0) hq.pos.ne').length_eq
    rw [List.length_append, Nat.prime_two.primeFactorsList_pow, List.length_replicate, add_comm] at h
    exact h
  have hlog : Real.logb 2 q ≤ (m : ℝ) - 2 := by
    have h := logb_two_nat_le_of_pow_le (u := m) (v := 1) (by decide) hn (by simpa using hqm)
    rw [show (n : ℕ) = 2 ^ 2 * q by rfl, logb_two_pow_mul 2 q hq.pos.ne'] at h
    norm_num at h
    linarith only [h]
  have hbR := primeFactorsList_length_le_odd_log hq
  have hbN : 3 * b ≤ 2 * (m - 2) := by
    have h : (3 : ℝ) * b ≤ 2 * ((m : ℝ) - (2 : ℕ)) := by
      norm_num
      linarith only [hbR, hlog]
    rw [← Nat.cast_sub (by omega : 2 ≤ m)] at h
    exact_mod_cast h
  have hweight : Real.logb 2 (chiefFactorWeight n) ≤ 1 + ((m : ℝ) - 2) ^ 3 / 15 := by
    have hW : (0 : ℝ) < chiefFactorWeight q := by exact_mod_cast chiefFactorWeight_pos q
    have hW₂ : chiefFactorWeight n = 2 * chiefFactorWeight q := by
      change chiefFactorWeight (2 ^ 2 * q) = _
      simpa only [show (2 + 1 : ℕ).choose 3 = 1 by decide, pow_one] using
        (show chiefFactorWeight (2 ^ 2 * q) = 2 ^ (2 + 1 : ℕ).choose 3 * chiefFactorWeight q
          from chiefFactorWeight_two_pow_mul hq)
    rw [hW₂, Nat.cast_mul, Nat.cast_ofNat, Real.logb_mul (by norm_num) hW.ne',
      Real.logb_self_eq_one (by norm_num)]
    have hqlog : 0 ≤ Real.logb 2 q := Real.logb_nonneg (by norm_num) (by exact_mod_cast hq.pos)
    have hc := div_le_div_of_nonneg_right (pow_le_pow_left₀ hqlog hlog 3) (by norm_num : (0 : ℝ) ≤ 15)
    have hw := chiefFactorWeight_log_le_of_odd hq
    linarith only [hc, hw]
  let A := (b + 2).factorial * chiefQuotientProduct n (b + 2) * chiefFactorWeight n
  have hA : gWith (fun G => Group.IsSolvable G) n ≤ A := by
    simpa only [A, hb] using gWith_solvable_le_chief_quotient_product n hn
  have hp : 0 < chiefQuotientProduct n (b + 2) := by
    unfold chiefQuotientProduct
    exact prod_pos fun i hi => Nat.div_pos
      (chiefQuotientDenominator_le hn.ne' (hb ▸ mem_range.mp hi))
      (by unfold chiefQuotientDenominator; positivity)
  have hpos : (0 : ℝ) < A := by
    exact_mod_cast Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) hp) (chiefFactorWeight_pos n)
  have hfact : Real.logb 2 (b + 2).factorial ≤ (Nat.clog 2 (b + 2).factorial : ℝ) := by
    simpa only [div_one, Nat.cast_one] using
      logb_two_nat_le_of_pow_le (v := 1) (by decide) (Nat.factorial_pos (b + 2))
        (by simpa using Nat.le_pow_clog (by decide : 1 < 2) (b + 2).factorial)
  have hsum : Real.logb 2 A + 6 ≤ higmanExponent m := by
    unfold A
    push_cast
    rw [Real.logb_mul (by positivity) (by exact_mod_cast (chiefFactorWeight_pos n).ne'),
      Real.logb_mul (by positivity) (by exact_mod_cast hp.ne')]
    have hcomp := chiefValuationTwoBits_le_higman hm (by omega) hbN
    have hprod := chiefQuotientProduct_log_le hn h₂ hb hqm
    unfold chiefValuationTwoBits at hcomp
    unfold oddOrderLogThreeLower at hprod
    push_cast at hcomp
    linarith only [hfact, hprod, hweight, hcomp]
  have hreal : (64 : ℝ) * A ≤ g (2 ^ m) := by
    calc
      _ = (2 : ℝ) ^ (Real.logb 2 A + 6) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hpos]
        norm_num
        ring
      _ ≤ _ := (Real.rpow_le_rpow_of_exponent_le (by norm_num) hsum).trans (higman_lower_bound (by omega))
  exact (Nat.mul_le_mul_left 64 hA).trans (by exact_mod_cast hreal)

/-- At binary valuation two, prime-power odd parts satisfy the full pointwise
comparison from exponent 57. Burnside's theorem makes every group solvable. -/
theorem g_four_mul_prime_power_le_of_fifty_seven_le {q m : ℕ} (hq : Odd q)
    (hp : IsPrimePow q) (hqm : 4 * q ≤ 2 ^ m) (hm : 57 ≤ m) : g (4 * q) ≤ g (2 ^ m) := by
  obtain ⟨p, e, hprime, _, rfl⟩ := (isPrimePow_nat_iff q).mp hp
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime p) := ⟨hprime⟩
  have hall : g (4 * p ^ e) = gWith (fun G => Group.IsSolvable G) (4 * p ^ e) := by
    unfold g gWith
    congr 2
    ext G
    exact ⟨fun hG => ⟨hG, burnside_solvable (a := 2) (b := e) (p := 2) (q := p) hG⟩, And.left⟩
  rw [hall]
  have h := mul_gWith_solvable_four_mul_le_g_two_pow hq hqm hm
  omega

end Erdos1160

/-- info: 'Erdos1160.mul_gWith_solvable_four_mul_le_g_two_pow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_gWith_solvable_four_mul_le_g_two_pow
