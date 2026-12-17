module

public import Erdos1160.OddOrderChiefEnvelope
public import Erdos1160.OddElementaryRelatorFiberCount
public import Erdos1160.HigmanClassTwoEffective
import OddOrder.FeitThompson
import Mathlib.Tactic.IntervalCases

/-!
# Pointwise counts for mixed odd orders in the middle exponents

The numerical check uses only the comparison exponent, the valuation at
three, and the total prime multiplicity. The chief-factor and mixed-order
envelopes give complementary bounds.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

/-- The upper bound for the cofactor multiplicity uses its least possible
prime factor, five. -/
private def oddMixedCofactorMultiplicity (m a : ℕ) : ℕ :=
  Nat.log 5 (2 ^ m / 3 ^ a)

/-- The two edge valuations use the integer bound on the cofactor before
taking its logarithm. -/
private def oddMixedCofactorBits (m a : ℕ) : ℚ :=
  if m = 16 ∧ a = 8 then 45 / 16
  else if m = 17 ∧ a = 9 then 7 / 3
  else m - a * (84 / 53 : ℚ)

private def oddMixedChiefBits (m a k : ℕ) : ℚ :=
  let b := oddMixedCofactorMultiplicity m a
  Nat.clog 2 k.factorial + (k : ℚ) * m - ((k + 1).choose 2 : ℚ) * (84 / 53) +
    ((a + 1).choose 3 : ℚ) * (317 / 200) +
    ((b : ℚ) ^ 2 - 1) / 6 * oddMixedCofactorBits m a

private def oddMixedEnvelopeBits (m a : ℕ) : ℚ :=
  let u := a * (317 / 200 : ℚ)
  let v := oddMixedCofactorBits m a
  u ^ 3 / (6 * (84 / 53) ^ 2) +
    (v ^ 3 + 9 * u * v ^ 2) / (6 * (58 / 25) ^ 2) + 3 / 2 * (u + v)

/-- The largest integer exponent that fits the evaluated Higman lower bound. -/
private def middleHigmanBits (m : ℕ) : ℕ :=
  Nat.log 2 (Higman.higmanLowerBoundEval m)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 0 in
private theorem oddMixedBits_le_higman {m : ℕ} (hm : 16 ≤ m) (hm' : m ≤ 26) :
    ∀ a < 17, 5 ≤ 2 ^ m / 3 ^ a →
      oddMixedEnvelopeBits m a ≤ middleHigmanBits m ∨
        ∀ k < 17, k ≤ a + oddMixedCofactorMultiplicity m a →
          oddMixedChiefBits m a k ≤ middleHigmanBits m := by
  interval_cases m <;> decide +kernel

private theorem logb_two_nat_le_of_pow_le {x u v : ℕ} (hv : 0 < v) (hx : 0 < x)
    (h : x ^ v ≤ 2 ^ u) : Real.logb 2 x ≤ (u : ℝ) / v := by
  have h' : Real.logb 2 ((x : ℝ) ^ v) ≤ Real.logb 2 ((2 : ℝ) ^ u) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast h)
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h'
  exact (le_div_iff₀ (by exact_mod_cast hv)).mpr (by simpa only [mul_comm] using h')

set_option exponentiation.threshold 320 in
private theorem logb_two_three_le : Real.logb 2 3 ≤ 317 / 200 := by
  simpa only [Nat.cast_ofNat] using
    logb_two_nat_le_of_pow_le (by decide) (by decide) (by decide : (3 : ℕ) ^ 200 ≤ 2 ^ 317)

private theorem five_le_cofactor_prime {n p : ℕ} (hn : Odd n) (hp : p.Prime)
    (hd : p ∣ ordCompl[3] n) : 5 ≤ p := by
  have htwo := hp.two_le
  have hp₂ : p ≠ 2 := fun h => hn.not_two_dvd_nat (h ▸ hd.trans (Nat.ordCompl_dvd n 3))
  have hp₃ : p ≠ 3 := fun h => Nat.not_dvd_ordCompl Nat.prime_three hn.pos.ne' (h ▸ hd)
  by_contra! h
  have he : p = 4 := by omega
  exact (by decide : ¬ Nat.Prime 4) (he ▸ hp)

private theorem oddMixedCofactorBits_bound {n m : ℕ} (hn : Odd n) (hnm : n ≤ 2 ^ m) :
    let a := n.factorization 3
    let q := ordCompl[3] n
    Real.logb 2 q ≤ (oddMixedCofactorBits m a : ℝ) := by
  let a := n.factorization 3
  let q := ordCompl[3] n
  have hprod : 3 ^ a * q = n := Nat.ordProj_mul_ordCompl_eq_self n 3
  have hq : 0 < q := Nat.ordCompl_pos 3 hn.pos.ne'
  have hqodd : Odd q := (Nat.odd_mul.mp (hprod.symm ▸ hn)).2
  have hq₃ : ¬ 3 ∣ q := Nat.not_dvd_ordCompl Nat.prime_three hn.pos.ne'
  change Real.logb 2 q ≤ (oddMixedCofactorBits m a : ℝ)
  unfold oddMixedCofactorBits
  split
  · rename_i he
    obtain ⟨rfl, ha⟩ := he
    have hmul : 3 ^ 8 * q ≤ 2 ^ 16 := by simpa only [← hprod, ha] using hnm
    have hq₇ : q ≤ 7 := by
      obtain ⟨t, ht⟩ := hqodd
      have hne : q ≠ 9 := fun h => hq₃ (h ▸ (by decide : 3 ∣ 9))
      norm_num at hmul
      omega
    have hpow : q ^ 16 ≤ 2 ^ 45 :=
      (Nat.pow_le_pow_left hq₇ _).trans (by decide)
    simpa only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] using
      logb_two_nat_le_of_pow_le (by decide : 0 < 16) hq hpow
  · split
    · rename_i he
      obtain ⟨rfl, ha⟩ := he
      have hmul : 3 ^ 9 * q ≤ 2 ^ 17 := by simpa only [← hprod, ha] using hnm
      have hq₅ : q ≤ 5 := by
        norm_num at hmul
        omega
      have hpow : q ^ 3 ≤ 2 ^ 7 :=
        (Nat.pow_le_pow_left hq₅ _).trans (by decide)
      simpa only [Rat.cast_div, Rat.cast_ofNat, Nat.cast_ofNat] using
        logb_two_nat_le_of_pow_le (by decide : 0 < 3) hq hpow
    · have hnlog : Real.logb 2 n ≤ (m : ℝ) :=
        by simpa only [div_one, Nat.cast_one] using
          logb_two_nat_le_of_pow_le (v := 1) (by decide) hn.pos (by simpa using hnm)
      have hsum : (a : ℝ) * Real.logb 2 3 + Real.logb 2 q = Real.logb 2 n := by
        have hprod' : (3 : ℝ) ^ a * q = n := by exact_mod_cast hprod
        rw [← hprod', Real.logb_mul (by positivity) (by exact_mod_cast hq.ne'), Real.logb_pow]
      have ha := mul_le_mul_of_nonneg_left oddOrderLogThreeLower_lt_logb.le
        (Nat.cast_nonneg a : (0 : ℝ) ≤ a)
      push_cast
      unfold oddOrderLogThreeLower at ha
      linarith only [hnlog, hsum, ha]

private theorem oddOrderEnvelope_mono {u u' v v' : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hu' : u ≤ u') (hv' : v ≤ v') :
    oddOrderEnvelope u v ≤ oddOrderEnvelope u' v' := by
  have hu₀ := hu.trans hu'
  unfold oddOrderEnvelope oddOrderLogThreeLower oddOrderLogFiveLower
  gcongr

private theorem oddMixedEnvelopeBits_bound {n m : ℕ} (hn : Odd n) (hnm : n ≤ 2 ^ m) :
    let a := n.factorization 3
    let q := ordCompl[3] n
    oddOrderEnvelope (a * Real.logb 2 3) (Real.logb 2 q) ≤ (oddMixedEnvelopeBits m a : ℝ) := by
  let a := n.factorization 3
  let q := ordCompl[3] n
  have hu := logb_two_three_le
  have hv := oddMixedCofactorBits_bound hn hnm
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.ordCompl_pos 3 hn.pos.ne'
  have h := oddOrderEnvelope_mono
    (mul_nonneg (Nat.cast_nonneg a) (Real.logb_nonneg (by norm_num) (by norm_num)))
    (Real.logb_nonneg (by norm_num) hq)
    (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg a)) hv
  change _ ≤ (oddMixedEnvelopeBits m a : ℝ)
  unfold oddMixedEnvelopeBits
  push_cast
  simpa only [oddOrderEnvelope, oddOrderLogThreeLower, oddOrderLogFiveLower] using h

private theorem oddMixedChiefBits_bound {n m : ℕ} (hn : Odd n) (hnm : n ≤ 2 ^ m)
    (hb : (ordCompl[3] n).primeFactorsList.length ≤ oddMixedCofactorMultiplicity m (n.factorization 3))
    (hb₁ : 1 ≤ oddMixedCofactorMultiplicity m (n.factorization 3)) :
    (gWith (fun G => Group.IsSolvable G) n : ℝ) ≤
      (2 : ℝ) ^ (oddMixedChiefBits m (n.factorization 3) n.primeFactorsList.length : ℝ) := by
  let a := n.factorization 3
  let b := oddMixedCofactorMultiplicity m a
  let k := n.primeFactorsList.length
  have hnlog : Real.logb 2 n ≤ (m : ℝ) :=
    by simpa only [div_one, Nat.cast_one] using
      logb_two_nat_le_of_pow_le (v := 1) (by decide) hn.pos (by simpa using hnm)
  have hfac : Real.logb 2 k.factorial ≤ (Nat.clog 2 k.factorial : ℝ) :=
    by simpa only [div_one, Nat.cast_one] using
      logb_two_nat_le_of_pow_le (v := 1) (by decide) (Nat.factorial_pos k)
        (by simpa using ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp
          (le_refl (Nat.clog 2 k.factorial))))
  have hthree := logb_two_three_le
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb₁
  have hcoef : 0 ≤ ((b : ℝ) ^ 2 - 1) / 6 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hbR 2
    linarith
  have hweight := (logb_chiefFactorWeight_le hb).trans
    (add_le_add (mul_le_mul_of_nonneg_left hthree (Nat.cast_nonneg ((a + 1).choose 3)))
      (mul_le_mul_of_nonneg_left (oddMixedCofactorBits_bound hn hnm) hcoef))
  have hwpos : (0 : ℝ) < chiefFactorWeight n := by
    unfold chiefFactorWeight
    push_cast
    exact Finset.prod_pos fun p hp => pow_pos (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos) _
  have hcount := gWith_solvable_le_odd_chief_envelope_log hn
  dsimp only at hcount
  rw [← Real.rpow_logb two_pos (by norm_num) hwpos, ← Real.rpow_add two_pos] at hcount
  refine hcount.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  change _ ≤ (oddMixedChiefBits m a k : ℝ)
  unfold oddMixedChiefBits
  push_cast
  have hk := mul_le_mul_of_nonneg_left hnlog (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  have htri := mul_le_mul_of_nonneg_left oddOrderLogThreeLower_lt_logb.le
    (Nat.cast_nonneg ((k + 1).choose 2) : (0 : ℝ) ≤ ↑((k + 1).choose 2))
  unfold oddOrderLogThreeLower at htri
  linarith only [hfac, hweight, hk, htri]

private theorem g_mixed_odd_le_middleHigmanBits {n m : ℕ} (hn : 1 < n) (hodd : Odd n)
    (hmixed : ¬ IsPrimePow n) (hnm : n ≤ 2 ^ m) (hm : 16 ≤ m) (hm' : m ≤ 26) :
    g n ≤ 2 ^ middleHigmanBits m := by
  let a := n.factorization 3
  let q := ordCompl[3] n
  let b := oddMixedCofactorMultiplicity m a
  let k := n.primeFactorsList.length
  have hq : 0 < q := Nat.ordCompl_pos 3 hodd.pos.ne'
  have hq₁ : q ≠ 1 := fun h =>
    hmixed ((exists_ordCompl_eq_one_iff_isPrimePow (by omega : n ≠ 1)).mpr ⟨3, Nat.prime_three, h⟩)
  have hq₅ : 5 ≤ q := (five_le_cofactor_prime hodd (Nat.minFac_prime hq₁) (Nat.minFac_dvd q)).trans
    (Nat.le_of_dvd hq (Nat.minFac_dvd q))
  have hprod : 3 ^ a * q = n := Nat.ordProj_mul_ordCompl_eq_self n 3
  have hcap : q ≤ 2 ^ m / 3 ^ a :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr (by rw [mul_comm, hprod]; exact hnm)
  have h₅ := hq₅.trans hcap
  have hb₁ : 1 ≤ b := Nat.le_log_of_pow_le (by decide) (by simpa using h₅)
  have hb : q.primeFactorsList.length ≤ b := by
    apply Nat.le_log_of_pow_le (by decide)
    refine le_trans ?_ hcap
    have h := List.pow_length_le_prod q.primeFactorsList 5 fun p hp =>
      five_le_cofactor_prime hodd (Nat.prime_of_mem_primeFactorsList hp) (Nat.dvd_of_mem_primeFactorsList hp)
    exact h.trans_eq (Nat.prod_primeFactorsList hq.ne')
  have hak : a ≤ k := by
    simpa only [Nat.primeFactorsList_count_eq] using (List.count_le_length (a := 3) (l := n.primeFactorsList))
  have hkb : k ≤ a + b := by
    have h := (Nat.perm_primeFactorsList_mul (pow_ne_zero a (by decide : (3 : ℕ) ≠ 0)) hq.ne').length_eq
    rw [hprod, List.length_append, Nat.prime_three.primeFactorsList_pow, List.length_replicate] at h
    exact h.le.trans (Nat.add_le_add_left hb a)
  have hk : k < 17 := by
    have hp := List.pow_length_le_prod n.primeFactorsList 3 fun p hp => by
      have hp' := (Nat.prime_of_mem_primeFactorsList hp).two_le
      have hp₂ : p ≠ 2 := fun h => hodd.not_two_dvd_nat (h ▸ Nat.dvd_of_mem_primeFactorsList hp)
      omega
    have h := hp.trans_eq (Nat.prod_primeFactorsList hodd.pos.ne')
    have hlt : 3 ^ k < 3 ^ 17 :=
      h.trans_lt (hnm.trans_lt ((Nat.pow_le_pow_right (by decide) hm').trans_lt (by decide)))
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp hlt
  let hsolvable (G : FiniteGrp.{0}) (ho : Odd (Nat.card G)) : Group.IsSolvable G :=
    OddOrder.feitThompson (G := G) ho
  have heq : g n = gWith (fun G => Group.IsSolvable G) n := by
    unfold g gWith
    have hs : {G : FiniteGrp.{0} | Nat.card G = n} =
        {G : FiniteGrp.{0} | Nat.card G = n ∧ Group.IsSolvable G} := by
      ext G
      exact ⟨fun h => ⟨h, hsolvable G (h.symm ▸ hodd)⟩, And.left⟩
    rw [hs]
  have hcount : (g n : ℝ) ≤ (2 : ℝ) ^ (middleHigmanBits m : ℝ) := by
    rcases oddMixedBits_le_higman hm hm' a (hak.trans_lt hk) h₅ with h | h
    · have hbound := mixedOddOrderCountBound_of_relator_fibers hsolvable
        oddElementaryRelatorFiberBound n hn hodd hmixed
      exact hbound.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        ((oddMixedEnvelopeBits_bound hodd hnm).trans (by exact_mod_cast h)))
    · rw [heq]
      exact (oddMixedChiefBits_bound hodd hnm hb hb₁).trans
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast h k hk hkb))
  rw [Real.rpow_natCast] at hcount
  exact_mod_cast hcount

/-- Every mixed odd order at most `2 ^ m` satisfies the pointwise comparison
for `16 ≤ m ≤ 26`. -/
theorem g_mixed_odd_le_g_two_pow_middle {n m : ℕ} (hn : 1 < n) (hodd : Odd n)
    (hmixed : ¬ IsPrimePow n) (hnm : n ≤ 2 ^ m) (hm : 16 ≤ m) (hm' : m ≤ 26) :
    g n ≤ g (2 ^ m) := by
  have hpos : Higman.higmanLowerBoundEval m ≠ 0 := by
    interval_cases m <;> decide +kernel
  exact (g_mixed_odd_le_middleHigmanBits hn hodd hmixed hnm hm hm').trans
    ((Nat.pow_log_le_self 2 hpos).trans (Higman.higmanLowerBoundEval_le m))

end Erdos1160

/-- info: 'Erdos1160.g_mixed_odd_le_g_two_pow_middle' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_mixed_odd_le_g_two_pow_middle
