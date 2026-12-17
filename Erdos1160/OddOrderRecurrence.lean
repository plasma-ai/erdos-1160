module

public import Erdos1160.FiniteOddOrders
public import Erdos1160.OddOrderEnvelopeSteps

/-!
# The solvable odd-order extension recurrence

The logarithmic masses of a quotient group convert each elementary abelian
extension cost into an increment of the odd-order envelope. The leftover
weight for each possible kernel order sums to less than one.
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- The base-two logarithmic mass on the prime three. -/
noncomputable def oddOrderThreeMass (n : ℕ) : ℝ := n.factorization 3 * Real.logb 2 3

/-- The base-two logarithmic mass on every prime except three. -/
noncomputable def oddOrderOtherMass (n : ℕ) : ℝ := Real.logb 2 ((ordCompl[3] n : ℕ) : ℝ)

/-- The odd-order envelope evaluated at the two masses of an order. -/
noncomputable def oddOrderMassEnvelope (n : ℕ) : ℝ :=
  oddOrderEnvelope (oddOrderThreeMass n) (oddOrderOtherMass n)

private theorem oddOrderThreeMass_nonneg (n : ℕ) : 0 ≤ oddOrderThreeMass n :=
  mul_nonneg (Nat.cast_nonneg _) (Real.logb_nonneg (by norm_num) (by norm_num))

private theorem oddOrderOtherMass_nonneg {n : ℕ} (hn : n ≠ 0) : 0 ≤ oddOrderOtherMass n :=
  Real.logb_nonneg (by norm_num) (by exact_mod_cast Nat.ordCompl_pos 3 hn)

private theorem oddOrderThreeMass_add_oddOrderOtherMass {n : ℕ} (hn : n ≠ 0) :
    oddOrderThreeMass n + oddOrderOtherMass n = Real.logb 2 n := by
  let q := ordCompl[3] n
  have hprod : (3 : ℝ) ^ n.factorization 3 * (q : ℝ) = n := by
    exact_mod_cast Nat.ordProj_mul_ordCompl_eq_self n 3
  calc
    _ = Real.logb 2 ((3 : ℝ) ^ n.factorization 3 * (q : ℝ)) := by
      rw [Real.logb_mul (by positivity) (by exact_mod_cast (Nat.ordCompl_pos 3 hn).ne'), Real.logb_pow]
      rfl
    _ = _ := congrArg (Real.logb 2) hprod

/-- The upper allowance in bits for adjoining an elementary abelian
kernel of order `p ^ r` to a quotient of order `q`. -/
noncomputable def oddOrderExtensionCost (q p r : ℕ) : ℝ :=
  let U := oddOrderThreeMass q
  let V := oddOrderOtherMass q
  let x := (r : ℝ) * Real.logb 2 p
  let y := (q.factorization p : ℝ) * Real.logb 2 p
  if p = 3 then
    x * U * (x + U) / (2 * oddOrderLogThreeLower ^ 2) +
      x ^ 2 * V / (oddOrderLogThreeLower * oddOrderLogFiveLower)
  else
    x * y * (x + y) / (2 * oddOrderLogFiveLower ^ 2) +
      x ^ 2 * (V - y) / oddOrderLogFiveLower ^ 2 +
      x ^ 2 * U / (oddOrderLogThreeLower * oddOrderLogFiveLower)

private theorem oddOrderExtensionCost_step {q p r : ℕ} (hq : q ≠ 0) (hp : p.Prime) :
    3 / 2 * ((r : ℝ) * Real.logb 2 p) + oddOrderExtensionCost q p r ≤
      oddOrderMassEnvelope (p ^ r * q) - oddOrderMassEnvelope q := by
  let x := (r : ℝ) * Real.logb 2 p
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hplog : 0 ≤ Real.logb 2 p :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hp.one_lt.le)
  have hx : 0 ≤ x := mul_nonneg (by positivity) hplog
  have hsum : oddOrderThreeMass (p ^ r * q) + oddOrderOtherMass (p ^ r * q) =
      oddOrderThreeMass q + oddOrderOtherMass q + x := by
    rw [oddOrderThreeMass_add_oddOrderOtherMass (mul_ne_zero (pow_ne_zero _ hp.ne_zero) hq),
      oddOrderThreeMass_add_oddOrderOtherMass hq, Nat.cast_mul, Nat.cast_pow,
      Real.logb_mul (pow_ne_zero _ hp_pos.ne') (by exact_mod_cast hq), Real.logb_pow]
    change (r : ℝ) * Real.logb 2 p + Real.logb 2 q = Real.logb 2 q + x
    exact add_comm _ _
  by_cases hp3 : p = 3
  · subst p
    have hU : oddOrderThreeMass (3 ^ r * q) = oddOrderThreeMass q + x := by
      unfold oddOrderThreeMass
      rw [Nat.factorization_mul (pow_ne_zero _ (by decide)) hq, Finsupp.add_apply,
        Nat.factorization_pow_self Nat.prime_three, Nat.cast_add]
      dsimp [x]
      ring
    have hV : oddOrderOtherMass (3 ^ r * q) = oddOrderOtherMass q := by linarith only [hsum, hU]
    rw [oddOrderMassEnvelope, oddOrderMassEnvelope, hU, hV]
    simpa [oddOrderExtensionCost, x, add_assoc] using
      (oddOrderEnvelope_three_step (U := oddOrderThreeMass q) (V := oddOrderOtherMass q) hx)
  · let y := (q.factorization p : ℝ) * Real.logb 2 p
    let z := oddOrderOtherMass q - y
    have hy : 0 ≤ y := mul_nonneg (by positivity) hplog
    have hndvd : ¬3 ∣ p := fun h => hp3 (((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm)
    have hz : 0 ≤ z := by
      have hdiv : p ^ q.factorization p ∣ ordCompl[3] q :=
        Nat.dvd_ordCompl_of_dvd_not_dvd (Nat.ordProj_dvd q p)
          (fun h => hndvd (Nat.prime_three.dvd_of_dvd_pow h))
      have hs := Nat.le_of_dvd (Nat.ordCompl_pos 3 hq) hdiv
      have h : Real.logb 2 ((p : ℝ) ^ q.factorization p) ≤ oddOrderOtherMass q :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast hs)
      rw [Real.logb_pow] at h
      exact sub_nonneg.mpr h
    have hU : oddOrderThreeMass (p ^ r * q) = oddOrderThreeMass q := by
      unfold oddOrderThreeMass
      rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hq, Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (fun h => hndvd (Nat.prime_three.dvd_of_dvd_pow h)),
        zero_add]
    have hV : oddOrderOtherMass (p ^ r * q) = oddOrderOtherMass q + x := by linarith only [hsum, hU]
    have hyz : y + z = oddOrderOtherMass q := by dsimp [z]; ring
    have h := oddOrderEnvelope_other_step (oddOrderThreeMass_nonneg q) hx hy hz
    rw [hyz] at h
    rw [oddOrderMassEnvelope, oddOrderMassEnvelope, hU, hV]
    simpa only [oddOrderExtensionCost, ite_eq_right hp3, x, y, z, add_assoc] using h

/-- The count recurrence supplied by elementary abelian extension counting. -/
def OddSolvableExtensionRecurrence : Prop :=
  ∀ n : ℕ, 1 < n → Odd n →
    (gWith (fun G => Group.IsSolvable G) n : ℝ) ≤
      ∑ i ∈ range n, ∑ j ∈ range n,
        let p := 2 * i + 3
        let r := j + 1
        if p.Prime ∧ p ^ r ∣ n then
          let q := n / p ^ r
          (2 : ℝ) ^ oddOrderExtensionCost q p r * gWith (fun G => Group.IsSolvable G) q
        else 0

private theorem extension_exp_le_weight_mul {q p r : ℕ} (hq : q ≠ 0) (hp : p.Prime) :
    (2 : ℝ) ^ oddOrderExtensionCost q p r * (2 : ℝ) ^ oddOrderMassEnvelope q ≤
      oddExtensionWeight p ^ r * (2 : ℝ) ^ oddOrderMassEnvelope (p ^ r * q) := by
  have hw : oddExtensionWeight p ^ r = (2 : ℝ) ^ (-(3 / 2 : ℝ) * (r * Real.logb 2 p)) := by
    rw [oddExtensionWeight_pow_eq_rpow]
    nth_rw 1 [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
      (by exact_mod_cast hp.pos : (0 : ℝ) < p)]
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  rw [hw, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith only [oddOrderExtensionCost_step (r := r) hq hp]

private theorem odd_solvable_count_le_envelope_step (hrec : OddSolvableExtensionRecurrence)
    {n : ℕ} (hn : 1 < n) (ho : Odd n)
    (hprev : ∀ q < n, Odd q →
      (gWith (fun G => Group.IsSolvable G) q : ℝ) ≤ (2 : ℝ) ^ oddOrderMassEnvelope q) :
    (gWith (fun G => Group.IsSolvable G) n : ℝ) ≤ (39 / 40 : ℝ) * (2 : ℝ) ^ oddOrderMassEnvelope n := by
  classical
  have hr := hrec n hn ho
  refine hr.trans ?_
  calc
    _ ≤ ∑ i ∈ range n, ∑ j ∈ range n,
        oddExtensionWeight (2 * i + 3) ^ (j + 1) * (2 : ℝ) ^ oddOrderMassEnvelope n := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      dsimp only
      let p := 2 * i + 3
      let r := j + 1
      by_cases hb : p.Prime ∧ p ^ r ∣ n
      · rw [ite_eq_left hb]
        let q := n / p ^ r
        have hprod : p ^ r * q = n := Nat.mul_div_cancel' hb.2
        have hq_odd : Odd q := (Nat.odd_mul.mp (hprod.symm ▸ ho)).2
        have hq_pos : q ≠ 0 := by intro h; rw [h, mul_zero] at hprod; omega
        have hpn : 1 < p ^ r := Nat.one_lt_pow (by omega) hb.1.one_lt
        have hq_lt : q < n := Nat.div_lt_self (by omega) hpn
        calc
          _ ≤ (2 : ℝ) ^ oddOrderExtensionCost q p r * (2 : ℝ) ^ oddOrderMassEnvelope q :=
            mul_le_mul_of_nonneg_left (hprev q hq_lt hq_odd) (by positivity)
          _ ≤ _ := hprod ▸ extension_exp_le_weight_mul (r := r) hq_pos hb.1
      · rw [ite_eq_right hb]
        unfold oddExtensionWeight
        positivity
    _ = (∑ i ∈ range n, ∑ j ∈ range n, oddExtensionWeight (2 * i + 3) ^ (j + 1)) *
        (2 : ℝ) ^ oddOrderMassEnvelope n := by simp only [sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (sum_oddExtensionWeight_pow_le n n) (by positivity)

/-- The elementary abelian extension recurrence implies the odd-order
envelope for every solvable group count. -/
theorem odd_solvable_count_le_envelope (hrec : OddSolvableExtensionRecurrence)
    (n : ℕ) (ho : Odd n) :
    (gWith (fun G => Group.IsSolvable G) n : ℝ) ≤ (2 : ℝ) ^ oddOrderMassEnvelope n := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : 1 < n
    · exact (odd_solvable_count_le_envelope_step hrec hn ho ih).trans
        (mul_le_of_le_one_left (by positivity) (by norm_num))
    · have hn0 : n ≠ 0 := by rintro rfl; exact (by decide : ¬ Odd (0 : ℕ)) ho
      have hn1 : n = 1 := by omega
      subst n
      have hg := g_eq_solvable_add_nonsolvable 1
      rw [g_one] at hg
      have hle : gWith (fun G => Group.IsSolvable G) 1 ≤ 1 := by omega
      have hm : oddOrderMassEnvelope 1 = 0 := by
        norm_num [oddOrderMassEnvelope, oddOrderEnvelope, oddOrderThreeMass, oddOrderOtherMass, Real.logb_one]
      rw [hm, Real.rpow_zero]
      exact_mod_cast hle

/-- The solvable odd-order count leaves one fortieth of the envelope for other classes. -/
theorem odd_solvable_count_le_envelope_fraction (hrec : OddSolvableExtensionRecurrence)
    {n : ℕ} (hn : 1 < n) (ho : Odd n) :
    (gWith (fun G => Group.IsSolvable G) n : ℝ) ≤ (39 / 40 : ℝ) * (2 : ℝ) ^ oddOrderMassEnvelope n :=
  odd_solvable_count_le_envelope_step hrec hn ho (fun q _ hq => odd_solvable_count_le_envelope hrec q hq)

/-- The odd-order theorem and the extension recurrence imply the mixed odd
count input used by the finite comparison. -/
theorem mixedOddOrderCountBound_of_recurrence
    (hsolvable : ∀ G : FiniteGrp.{0}, Odd (Nat.card G) → Group.IsSolvable G)
    (hrec : OddSolvableExtensionRecurrence) : MixedOddOrderCountBound := by
  intro n _ ho _
  have heq : g n = gWith (fun G => Group.IsSolvable G) n := by
    unfold g gWith
    have hs : {G : FiniteGrp.{0} | Nat.card G = n} =
        {G : FiniteGrp.{0} | Nat.card G = n ∧ Group.IsSolvable G} := by
      ext G
      refine ⟨fun h => ⟨h, hsolvable G (h.symm ▸ ho)⟩, And.left⟩
    rw [hs]
  rw [heq]
  exact odd_solvable_count_le_envelope hrec n ho

end Erdos1160

/-- info: 'Erdos1160.odd_solvable_count_le_envelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.odd_solvable_count_le_envelope

/-- info: 'Erdos1160.mixedOddOrderCountBound_of_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mixedOddOrderCountBound_of_recurrence
