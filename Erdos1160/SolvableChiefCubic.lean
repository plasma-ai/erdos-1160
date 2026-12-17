module

public import Erdos1160.Hypotheses
public import Erdos1160.OddOrderRecurrence
public import Erdos1160.OddParts
import Erdos1160.SmallValues
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.FieldSimp
import all Erdos1160.ChiefFactorLogBound
import all Erdos1160.CumulativeElevenSolvableChiefFactorCounts
import all Erdos1160.OddOrderRecurrence

/-!
# A cubic bound for solvable groups

Separate the logarithm of the order into the contributions of two, three,
and the remaining primes. For a chief factor of order `p^r` the cubic term
for its prime pays for the extension data. A factor of order two has trivial
action, and a factor of order three has at most `2^a` actions when the binary
exponent of the quotient is `a`. Consequently a coefficient of `2/3` suffices
on each mixed term.

The prefactor `n²` assigns weight `1/d²` to the branch with kernel order `d`,
since the quotient has order `n/d`. The branch at two has weight one quarter.
The other weights sum to at most one half, leaving one quarter for groups
with trivial solvable radical.
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- The exponent in the solvable group bound, apart from the prefactor `n²`.
Its arguments are the binary logarithms of the two-part, three-part and
remaining factor of the order. -/
noncomputable def chiefCubic (a y z : ℝ) : ℝ :=
  a ^ 3 / 6 + y ^ 3 / 15 + z ^ 3 / 18 + 2 / 3 * (a * y + a * z + y * z)

/-- Completing the square in each variable gives a bound in their sum alone. -/
theorem chiefCubic_lower {a y z : ℝ} (ha : 0 ≤ a) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    (a + y + z) ^ 2 / 3 - (a + y + z) / 2 ≤ chiefCubic a y z := by
  unfold chiefCubic
  linarith only [mul_nonneg ha (sq_nonneg (a - 3)), mul_nonneg hy (sq_nonneg (y - 3)),
    mul_nonneg hz (sq_nonneg (z - 3)), pow_nonneg ha 3, pow_nonneg hy 3]

private noncomputable def chiefExponent (n : ℕ) : ℝ :=
  chiefCubic (n.factorization 2) (oddOrderThreeMass n) (oddOrderOtherMass (oddPart n))

/-- The three logarithmic contributions add up to the logarithm of the order. -/
theorem log_two_three_other {n : ℕ} (hn : 0 < n) :
    (n.factorization 2 : ℝ) + oddOrderThreeMass n + oddOrderOtherMass (oddPart n) =
      Real.logb 2 n := by
  have ht : oddOrderThreeMass (oddPart n) = oddOrderThreeMass n := by
    unfold oddOrderThreeMass oddPart
    rw [Nat.factorization_ordCompl, Finsupp.erase_ne (by decide : 3 ≠ (2 : ℕ))]
  have h := logb_two_pow_mul (n.factorization 2) (oddPart n) (odd_oddPart hn.ne').pos.ne'
  rw [two_pow_mul_oddPart] at h
  rw [add_assoc, ← ht, oddOrderThreeMass_add_oddOrderOtherMass (odd_oddPart hn.ne').pos.ne']
  exact h.symm

/-- At rank at least two, the cubic increment also covers the entire
contribution of this prime to the action count. -/
private theorem rank_increment (e r : ℕ) (hr : 0 < r) :
    (if r = 1 then (0 : ℝ) else e) + r * ((e + 1).choose 2 : ℝ) ≤
      ((e + (r : ℝ)) ^ 3 - (e : ℝ) ^ 3) / 6 := by
  rw [Nat.cast_choose_two]
  push_cast
  split
  · next h => subst r; norm_num; linarith
  · next h =>
      have hr₂ : (2 : ℝ) ≤ r := by exact_mod_cast (show 2 ≤ r by omega)
      have hh : 0 ≤ (r : ℝ) ^ 2 - r - 2 := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr hr₂) (show 0 ≤ (r : ℝ) + 1 by positivity)]
      nlinarith only [mul_nonneg hh (Nat.cast_nonneg (α := ℝ) e),
        pow_nonneg (Nat.cast_nonneg (α := ℝ) r) 3]

/-- At primes at least five, even a one-dimensional kernel leaves enough
room to count the full action of the part coprime to six. -/
private theorem other_increment {c v : ℝ} {e r : ℕ} (hc : 58 / 25 ≤ c) (hr : 0 < r)
    (hv : c * e ≤ v) :
    v + c * r * ((e + 1).choose 2 : ℝ) ≤ ((v + c * r) ^ 3 - v ^ 3) / 18 := by
  have hc₀ : 0 < c := by linarith only [hc]
  have hv₀ : 0 ≤ v := le_trans (by positivity) hv
  have hr₁ : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hc₂ : 16 ≤ 3 * c ^ 2 := by nlinarith only [hc]
  have hc₃ : 12 ≤ c ^ 3 := by
    exact (by norm_num : (12 : ℝ) ≤ (58 / 25) ^ 3).trans (pow_le_pow_left₀ (by norm_num) hc 3)
  have hs : 9 * c * (e : ℝ) ^ 2 ≤ (3 * c - 3) * v ^ 2 := by
    have h₁ : 9 ≤ (3 * c - 3) * c := by nlinarith only [hc]
    have h₂ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ c * (e : ℝ) ^ 2 by positivity)
    have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hv 2)
      (show 0 ≤ 3 * c - 3 by linarith only [hc])
    linarith only [h₂, h₃]
  have hbase : 18 * v + 9 * c * ((e : ℝ) ^ 2 + e) ≤ 3 * c * v ^ 2 + 3 * c ^ 2 * v + c ^ 3 := by
    linarith only [hs, hv, mul_le_mul_of_nonneg_right hc₂ hv₀, hc₃, sq_nonneg (6 * v - 11)]
  have hsq : (r : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith only [hr₁]
  have hcube : (r : ℝ) ≤ (r : ℝ) ^ 3 := hsq.trans
    (pow_le_pow_right₀ hr₁ (by decide : 2 ≤ 3))
  rw [Nat.cast_choose_two]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hbase (Nat.cast_nonneg (α := ℝ) r),
    mul_le_mul_of_nonneg_right hr₁ hv₀,
    mul_le_mul_of_nonneg_left hsq (show 0 ≤ c ^ 2 * v by positivity),
    mul_le_mul_of_nonneg_left hcube (show 0 ≤ c ^ 3 by positivity)]

private theorem binary_chief_step {q r : ℕ} (hq : 0 < q) (hr : 1 ≤ r) :
    Real.logb 2 (refinedChiefActionCount (2 ^ r) q) +
        (r : ℝ) * ((q.factorization 2 + 1).choose 2 : ℝ) ≤
      chiefExponent (2 ^ r * q) - chiefExponent q := by
  have he : (2 ^ r * q).factorization 2 = r + q.factorization 2 := by
    rw [Nat.factorization_mul (by positivity) hq.ne', Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two]
  have hy : oddOrderThreeMass (2 ^ r * q) = oddOrderThreeMass q := by
    unfold oddOrderThreeMass
    rw [Nat.factorization_mul (by positivity) hq.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (fun h =>
        (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)), zero_add]
  have hz : oddOrderOtherMass (oddPart (2 ^ r * q)) = oddOrderOtherMass (oddPart q) := by
    have h := log_two_three_other (n := 2 ^ r * q) (by positivity)
    rw [he, hy, Nat.cast_add, logb_two_pow_mul r q hq.ne'] at h
    linarith only [h, log_two_three_other hq]
  have hyz := add_nonneg (oddOrderThreeMass_nonneg q)
    (oddOrderOtherMass_nonneg (odd_oddPart hq.ne').pos.ne')
  have hc := rank_increment (q.factorization 2) r hr
  unfold chiefExponent chiefCubic
  rw [he, hy, hz, Nat.cast_add]
  by_cases h : r = 1
  · subst r
    rw [show refinedChiefActionCount (2 ^ 1) q = 1 by simp [refinedChiefActionCount],
      Nat.cast_one, Real.logb_one]
    rw [ite_eq_left rfl, Nat.cast_one] at hc
    linarith only [hc, hyz]
  · have hr₂ : (2 : ℝ) ≤ r := by exact_mod_cast (show 2 ≤ r by omega)
    have ht : 4 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ r)
    rw [refinedChiefActionCount, ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ite_eq_right h] at hc
    linarith only [hc, log_two_three_other hq, hyz, mul_le_mul_of_nonneg_right hr₂ hyz]

private theorem three_increment {e r : ℕ} (hr : 1 ≤ r) :
    (if r = 1 then (0 : ℝ) else e * Real.logb 2 3) +
        Real.logb 2 3 * r * ((e + 1).choose 2 : ℝ) ≤
      ((e * Real.logb 2 3 + Real.logb 2 3 * r) ^ 3 - (e * Real.logb 2 3) ^ 3) / 15 := by
  let c := Real.logb 2 3
  have hc : 84 / 53 ≤ c := oddOrderLogThreeLower_lt_logb.le
  have hc₀ : 0 ≤ c := by linarith only [hc]
  have hc₂ : 5 / 2 ≤ c ^ 2 := by nlinarith only [hc]
  have hd : 0 ≤ (e + (r : ℝ)) ^ 3 - (e : ℝ) ^ 3 :=
    sub_nonneg.mpr (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right (by positivity)) 3)
  have hh := mul_le_mul_of_nonneg_left (rank_increment e r hr) hc₀
  have hcube := mul_le_mul_of_nonneg_right hc₂ (mul_nonneg hc₀ hd)
  dsimp [c] at hh hcube
  split_ifs at * <;> linarith only [hh, hcube]

private theorem odd_chief_step {q p r : ℕ} (hq : 0 < q) (hp : p.Prime) (hp₂ : p ≠ 2)
    (hr : 1 ≤ r) :
    Real.logb 2 (refinedChiefActionCount (p ^ r) q) +
        (Real.logb 2 p * r) * ((q.factorization p + 1).choose 2 : ℝ) ≤
      chiefExponent (p ^ r * q) - chiefExponent q := by
  have hodd := hp.odd_of_ne_two hp₂
  have he : (p ^ r * q).factorization 2 = q.factorization 2 := by
    rw [Nat.factorization_mul (pow_ne_zero r hp.ne_zero) hq.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hodd.pow.not_two_dvd_nat, zero_add]
  have hp₀ : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hsum := log_two_three_other (mul_pos (pow_pos hp.pos r) hq)
  rw [he, Nat.cast_mul, Nat.cast_pow, Real.logb_mul (pow_ne_zero _ hp₀)
    (by exact_mod_cast hq.ne'), Real.logb_pow] at hsum
  have hne : p ^ r ≠ 2 :=
    fun h => hp₂ (prime_power_parameters_eq_prime hp Nat.prime_two hr h).1
  have hlog : 3 / 2 ≤ Real.logb 2 p := by
    have hp₃ : 3 ≤ p := by
      have := hp.two_le
      omega
    exact (by norm_num : (3 / 2 : ℝ) ≤ 84 / 53).trans
      (oddOrderLogThreeLower_lt_logb.le.trans
        (Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hp₃)))
  have hx : 1 ≤ 2 / 3 * (Real.logb 2 p * r) := by
    have hr₁ : (1 : ℝ) ≤ r := by exact_mod_cast hr
    linarith only [hlog, mul_le_mul_of_nonneg_left hr₁ (show 0 ≤ Real.logb 2 p by linarith)]
  rw [refinedChiefActionCount, ite_eq_right hne]
  unfold chiefExponent chiefCubic
  rw [he]
  by_cases hp₃ : p = 3
  · subst p
    have hy : oddOrderThreeMass (3 ^ r * q) = oddOrderThreeMass q + Real.logb 2 3 * r := by
      unfold oddOrderThreeMass
      rw [Nat.factorization_mul (by positivity) hq.ne', Finsupp.add_apply,
        Nat.factorization_pow_self Nat.prime_three, Nat.cast_add]
      ring
    have hz : oddOrderOtherMass (oddPart (3 ^ r * q)) = oddOrderOtherMass (oddPart q) := by
      rw [Nat.cast_ofNat, hy] at hsum
      linarith only [hsum, log_two_three_other hq]
    rw [hy, hz, Nat.cast_ofNat]
    rw [Nat.cast_ofNat] at hx
    have hzz := oddOrderOtherMass_nonneg (odd_oddPart hq.ne').pos.ne'
    have hcross := mul_le_mul_of_nonneg_right hx
      (add_nonneg (Nat.cast_nonneg (α := ℝ) (q.factorization 2)) hzz)
    have hc := three_increment (e := q.factorization 3) hr
    by_cases h : r = 1
    · rw [ite_eq_left (show 3 ^ r = 3 by rw [h, pow_one]),
        ← Nat.factorization_def q Nat.prime_two, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]
      rw [ite_eq_left h] at hc
      unfold oddOrderThreeMass
      linarith only [hc, hcross, hzz]
    · rw [ite_eq_right (fun heq => h (prime_power_parameters_eq_prime hp hp hr heq).2)]
      rw [ite_eq_right h] at hc
      have hs := log_two_three_other hq
      unfold oddOrderThreeMass at hs ⊢
      linarith only [hc, hcross, hs]
  · have hndvd : ¬3 ∣ p := fun h => hp₃ ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
    have hy : oddOrderThreeMass (p ^ r * q) = oddOrderThreeMass q := by
      unfold oddOrderThreeMass
      rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hq.ne', Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (fun h => hndvd (Nat.prime_three.dvd_of_dvd_pow h)),
        zero_add]
    have hz : oddOrderOtherMass (oddPart (p ^ r * q)) =
        oddOrderOtherMass (oddPart q) + Real.logb 2 p * r := by
      linarith only [hsum, log_two_three_other hq, hy]
    have hp₅ : 5 ≤ p := by
      have := hp.two_le
      have : p ≠ 4 := fun h => (by decide : ¬Nat.Prime 4) (h ▸ hp)
      omega
    have hc : 58 / 25 ≤ Real.logb 2 p := oddOrderLogFiveLower_lt_logb.le.trans
      (Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hp₅))
    have hv : Real.logb 2 p * q.factorization p ≤ oddOrderOtherMass (oddPart q) := by
      have hd : p ^ q.factorization p ∣ ordCompl[3] (oddPart q) :=
        Nat.dvd_ordCompl_of_dvd_not_dvd
          (Nat.dvd_ordCompl_of_dvd_not_dvd (Nat.ordProj_dvd q p) hodd.pow.not_two_dvd_nat)
          (fun h => hndvd (Nat.prime_three.dvd_of_dvd_pow h))
      have hs := Nat.le_of_dvd (Nat.ordCompl_pos 3 (odd_oddPart hq.ne').pos.ne') hd
      rw [mul_comm, ← Real.logb_pow]
      exact Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast pow_pos hp.pos _)
        (by exact_mod_cast hs)
    have hcross := mul_le_mul_of_nonneg_right hx
      (add_nonneg (Nat.cast_nonneg (α := ℝ) (q.factorization 2)) (oddOrderThreeMass_nonneg q))
    rw [ite_eq_right (fun h => hp₃ (prime_power_parameters_eq_prime hp Nat.prime_three hr h).1),
      hy, hz]
    linarith only [log_two_three_other hq, hcross, other_increment hc hr hv]

private theorem chief_cost_le {d q : ℕ} (hd : IsPrimePow d) (hq : 0 < q) :
    (2 : ℝ) ^ chiefExponent q *
        ((refinedChiefActionCount d q *
          d ^ (q.factorization d.minFac + 1).choose 2 : ℕ) : ℝ) ≤
      (2 : ℝ) ^ chiefExponent (d * q) := by
  obtain ⟨p, r, hp, hr, rfl⟩ := (isPrimePow_nat_iff d).mp hd
  have ha : 0 < refinedChiefActionCount (p ^ r) q := by
    unfold refinedChiefActionCount
    split_ifs <;> positivity
  have hp₀ := hp.pos
  rw [← Real.logb_le_iff_le_rpow (by norm_num) (by positivity), hp.pow_minFac hr.ne',
    Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Real.logb_mul (by positivity) (by positivity),
    Real.logb_rpow (by norm_num) (by norm_num), Real.logb_mul (by positivity) (by positivity),
    Real.logb_pow, Real.logb_pow]
  by_cases hp₂ : p = 2
  · subst p
    rw [Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num)]
    linarith only [binary_chief_step hq hr]
  · linarith only [odd_chief_step hq hp hp₂ hr]

private theorem sum_inverse_squares_le {n : ℕ} (hn : 2 ≤ n) :
    ∑ d ∈ Ico 2 (n + 1), 1 / (d : ℝ) ^ 2 ≤ 3 / 4 - 1 / (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [Finset.sum_Ico_succ_top]
  | succ n hn ih =>
    rw [sum_Ico_succ_top (by omega : 2 ≤ n + 1)]
    refine (add_le_add_left ih _).trans ?_
    have h : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    push_cast
    field_simp
    linarith

private theorem sum_quotient_squares_le {n : ℕ} (hn : 2 ≤ n) :
    ∑ d ∈ n.divisors.filter IsPrimePow, ((n / d : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 * (3 / 4) := by
  have hs : n.divisors.filter IsPrimePow ⊆ Ico 2 (n + 1) := by
    intro d hd
    obtain ⟨h, hp⟩ := mem_filter.mp hd
    have hle := Nat.le_of_dvd (by omega : 0 < n) (Nat.dvd_of_mem_divisors h)
    have := hp.ne_zero
    have := hp.ne_one
    exact mem_Ico.mpr ⟨by omega, by omega⟩
  calc
    _ ≤ ∑ d ∈ Ico 2 (n + 1), ((n / d : ℕ) : ℝ) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => sq_nonneg _
    _ ≤ ∑ d ∈ Ico 2 (n + 1), (n : ℝ) ^ 2 * (1 / (d : ℝ) ^ 2) := by
      refine sum_le_sum fun d _ => ?_
      rw [mul_one_div, ← div_pow]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) Nat.cast_div_le 2
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        ((sum_inverse_squares_le hn).trans (sub_le_self _ (by positivity))) (sq_nonneg _)

/-- A chief-factor recurrence can reserve a quarter of its bound at each
nontrivial order for classes counted without an elementary abelian kernel. -/
private theorem count_le_log_cubic_of_recurrence (f : ℕ → ℕ) (h₁ : f 1 ≤ 1)
    {n : ℕ} (hn : 0 < n)
    (hstep : ∀ t, t ∣ n → 1 < t →
      (f t : ℝ) ≤ (t : ℝ) ^ 2 * 2 ^ chiefExponent t / 4 +
        ∑ d ∈ t.divisors.filter IsPrimePow,
          let q := t / d
          (f q : ℝ) * ((refinedChiefActionCount d q *
            d ^ (q.factorization d.minFac + 1).choose 2 : ℕ) : ℝ)) :
    (f n : ℝ) ≤ (2 : ℝ) ^ (2 * Real.logb 2 n +
      chiefCubic (n.factorization 2) (oddOrderThreeMass n) (oddOrderOtherMass (oddPart n))) := by
  have hle (t : ℕ) (ht : 0 < t) (htn : t ∣ n) :
      (f t : ℝ) ≤ (t : ℝ) ^ 2 * 2 ^ chiefExponent t := by
    induction t using Nat.strong_induction_on with
    | h t ih =>
      by_cases ht₁ : 1 < t
      · refine (hstep t htn ht₁).trans ?_
        have hqsum := mul_le_mul_of_nonneg_right (sum_quotient_squares_le ht₁)
          (by positivity : (0 : ℝ) ≤ 2 ^ chiefExponent t)
        refine le_trans (b := (t : ℝ) ^ 2 * 2 ^ chiefExponent t / 4 +
          (t : ℝ) ^ 2 * (3 / 4) * 2 ^ chiefExponent t) ?_ (by exact le_of_eq (by ring))
        apply add_le_add le_rfl
        refine le_trans ?_ hqsum
        rw [sum_mul]
        refine sum_le_sum fun d hd => ?_
        obtain ⟨hd', hp⟩ := mem_filter.mp hd
        have hdt := Nat.dvd_of_mem_divisors hd'
        have hd₁ : 1 < d := by
          have := hp.ne_zero
          have := hp.ne_one
          omega
        have hq := Nat.div_pos (Nat.le_of_dvd ht hdt) (by omega)
        have hc := chief_cost_le hp hq
        rw [Nat.mul_div_cancel' hdt] at hc
        have hqt : t / d ∣ t := Nat.div_dvd_of_dvd hdt
        refine (mul_le_mul_of_nonneg_right (ih _ (Nat.div_lt_self ht hd₁) hq (hqt.trans htn))
          (Nat.cast_nonneg _)).trans ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hc (sq_nonneg _)
      · have ht' : t = 1 := by omega
        subst t
        simpa [chiefExponent, chiefCubic, oddPart, oddOrderThreeMass, oddOrderOtherMass]
          using (Nat.cast_le (α := ℝ)).mpr h₁
  refine (hle n hn dvd_rfl).trans_eq ?_
  rw [show (n : ℝ) ^ 2 = (2 : ℝ) ^ (2 * Real.logb 2 n) by
    rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_logb (by norm_num) (by norm_num) (by exact_mod_cast hn)]
    norm_num, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  rfl

/-- A uniform cubic bound for the number of solvable groups of each positive order. -/
theorem solvable_count_le_log_cubic {n : ℕ} (hn : 0 < n) :
    (gWith (fun G => Group.IsSolvable G) n : ℝ) ≤
      (2 : ℝ) ^ (2 * Real.logb 2 n +
        chiefCubic (n.factorization 2) (oddOrderThreeMass n) (oddOrderOtherMass (oddPart n))) := by
  apply count_le_log_cubic_of_recurrence _ gWith_solvable_one_le hn
  intro t _ ht
  have h := (Nat.cast_le (α := ℝ)).mpr (gWith_solvable_le_sum_refined_chief_factors t ht)
  simp only [Nat.cast_sum, Nat.cast_mul] at h ⊢
  exact h.trans (le_add_of_nonneg_left (by positivity))

end Erdos1160

/-- info: 'Erdos1160.solvable_count_le_log_cubic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.solvable_count_le_log_cubic
