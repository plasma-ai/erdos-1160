module

public import Erdos1160.FiniteNormalPrime
public import Erdos1160.FinitePrimePowerRemainder
public import Mathlib.Data.Nat.Factorization.PrimePow

/-!
# From the odd-order envelopes to the finite comparison

Every composite odd order is either a prime power or has a prime factor at
least five after removing its factor of three. In both cases the count
envelope falls below the Higman exponent by enough to sum over every
possible order.
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- The prime-power count required for the odd-order argument. -/
def OddPrimePowerCountBound : Prop :=
  ∀ p e : ℕ, p.Prime → p ≠ 2 → 2 ≤ e →
    (g (p ^ e) : ℝ) ≤ (e : ℝ) * (p : ℝ) ^ ((e : ℝ) ^ 3 / 8)

/-- The uniform estimate implies the per-order Higman budget. -/
theorem OddPrimePowerCountBound.toHigmanBound (h : OddPrimePowerCountBound) :
    OddPrimePowerHigmanBound := by
  intro p e m hm hp hp₃ he hpm
  exact (h p e hp (by omega) he).trans_lt (oddPrimePower_order_bound_lt_higman hm hp₃ hpm)

/-- The count envelope for odd orders with multiple prime factors.
The mass on three and the mass on all other primes enter separately. -/
def MixedOddOrderCountBound : Prop :=
  ∀ n : ℕ, 1 < n → Odd n → ¬ IsPrimePow n →
    (g n : ℝ) ≤ (2 : ℝ) ^ oddOrderEnvelope
      (n.factorization 3 * Real.logb 2 3) (Real.logb 2 ((ordCompl[3] n : ℕ) : ℝ))

/-- The count envelope for mixed odd orders below `2 ^ T`. -/
def MixedOddOrderCountBoundBelow (T : ℕ) : Prop :=
  ∀ n : ℕ, 1 < n → n < 2 ^ T → Odd n → ¬ IsPrimePow n →
    (g n : ℝ) ≤ (2 : ℝ) ^ oddOrderEnvelope
      (n.factorization 3 * Real.logb 2 3) (Real.logb 2 ((ordCompl[3] n : ℕ) : ℝ))

private theorem odd_composite_order_lt {m n : ℕ} (hm : 27 ≤ m) (hn : 1 < n) (hnm : n < 2 ^ m)
    (ho : Odd n) (hnp : ¬ n.Prime) (hpowers : OddPrimePowerHigmanBound)
    (hmixed : MixedOddOrderCountBoundBelow m) :
    (g n : ℝ) < (2 : ℝ) ^ (higmanExponent m - m - 10) := by
  by_cases hpow : IsPrimePow n
  · obtain ⟨p, e, hp, he, hpe⟩ := (isPrimePow_nat_iff n).mp hpow
    have hpodd : p ≠ 2 := by
      rintro rfl
      exact ho.not_two_dvd_nat (hpe ▸ dvd_pow_self 2 he.ne')
    have he2 : 2 ≤ e := by
      by_contra h
      have he1 : e = 1 := by omega
      have hp_eq : p = n := by simpa [he1] using hpe
      exact hnp (hp_eq ▸ hp)
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hsize : p ^ e ≤ 2 ^ m := hpe ▸ hnm.le
    exact hpe ▸ hpowers hm hp hp3 he2 hsize
  · let a := n.factorization 3
    let k := ordCompl[3] n
    have hn0 : n ≠ 0 := by omega
    have hne1 : n ≠ 1 := by omega
    have hk0 : 0 < k := Nat.ordCompl_pos 3 hn0
    have hk1 : k ≠ 1 := fun h =>
      hpow ((exists_ordCompl_eq_one_iff_isPrimePow hne1).mpr ⟨3, Nat.prime_three, h⟩)
    have hqprime := Nat.minFac_prime hk1
    have hqdiv : k.minFac ∣ k := Nat.minFac_dvd k
    have hq2 : k.minFac ≠ 2 := fun h => ho.not_two_dvd_nat
      (h ▸ hqdiv.trans (Nat.ordCompl_dvd n 3))
    have hq3 : k.minFac ≠ 3 := by
      intro h
      rw [h] at hqdiv
      exact Nat.not_dvd_ordCompl Nat.prime_three hn0 hqdiv
    have hk5 : 5 ≤ k := by
      have hq5 : 5 ≤ k.minFac := by
        by_contra h
        have hq4 : k.minFac = 4 := by have := hqprime.two_le; omega
        exact (by decide : ¬ Nat.Prime 4) (hq4 ▸ hqprime)
      exact hq5.trans (Nat.le_of_dvd hk0 hqdiv)
    let u : ℝ := a * Real.logb 2 3
    let v : ℝ := Real.logb 2 k
    have hu : 0 ≤ u :=
      mul_nonneg (Nat.cast_nonneg _) (Real.logb_nonneg (by norm_num) (by norm_num))
    have hv : oddOrderLogFiveLower ≤ v :=
      oddOrderLogFiveLower_lt_logb.le.trans
        (Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hk5))
    have hprod : (3 : ℝ) ^ a * (k : ℝ) = n := by
      exact_mod_cast Nat.ordProj_mul_ordCompl_eq_self n 3
    have hsum : u + v = Real.logb 2 n := by
      calc
        _ = Real.logb 2 ((3 : ℝ) ^ a * (k : ℝ)) := by
          rw [Real.logb_mul (by positivity) (by exact_mod_cast hk0.ne'), Real.logb_pow]
        _ = _ := congrArg (Real.logb 2) hprod
    have huv : u + v ≤ m := by
      rw [hsum, Real.logb_le_iff_le_rpow (by norm_num) (by exact_mod_cast Nat.pos_of_ne_zero hn0),
        Real.rpow_natCast]
      exact_mod_cast hnm.le
    have hcmp := oddOrderEnvelope_add_range_lt_higman hm hu hv huv
    have hcount : (g n : ℝ) ≤ (2 : ℝ) ^ oddOrderEnvelope u v := hmixed n hn hnm ho hpow
    refine hcount.trans_lt ?_
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)

private theorem odd_composite_orders_bound_higman_of_local_envelope {m : ℕ} (hm : 27 ≤ m)
    (hpowers : OddPrimePowerHigmanBound) (hmixed : MixedOddOrderCountBoundBelow m) :
    (1024 : ℝ) * ∑ n ∈ Ico 1 (2 ^ m) with Odd n ∧ n ≠ 1 ∧ ¬ n.Prime, (g n : ℝ) ≤
      (2 : ℝ) ^ higmanExponent m := by
  classical
  let s := {n ∈ Ico 1 (2 ^ m) | Odd n ∧ n ≠ 1 ∧ ¬ n.Prime}
  let B := (2 : ℝ) ^ (higmanExponent m - m - 10)
  have hcard : s.card ≤ 2 ^ m :=
    (card_filter_le (Ico 1 (2 ^ m)) _).trans (by rw [Nat.card_Ico]; exact Nat.sub_le _ _)
  have hsum : (∑ n ∈ s, (g n : ℝ)) ≤ (2 : ℝ) ^ m * B := by
    calc
      _ ≤ ∑ _n ∈ s, B := by
        refine sum_le_sum fun n hn => ?_
        obtain ⟨hn', ho, hn1, hnp⟩ := mem_filter.mp hn
        obtain ⟨h1, hnm⟩ := mem_Ico.mp hn'
        exact (odd_composite_order_lt hm (by omega) hnm ho hnp hpowers hmixed).le
      _ = (s.card : ℝ) * B := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  have hB : 1024 * ((2 : ℝ) ^ m * B) = (2 : ℝ) ^ higmanExponent m := by
    have hpow : (2 : ℝ) ^ (10 : ℝ) = 1024 := by
      norm_num [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [← hpow, ← Real.rpow_natCast, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
    congr 1
    ring
  exact (mul_le_mul_of_nonneg_left hsum (by norm_num)).trans_eq hB

/-- The two per-order odd count envelopes use at most one part in 1024 of
the Higman lower bound even when all composite odd orders are counted together. -/
theorem odd_composite_orders_bound_higman_of_prime_power_budget {m : ℕ} (hm : 27 ≤ m)
    (hpowers : OddPrimePowerHigmanBound) (hmixed : MixedOddOrderCountBound) :
    (1024 : ℝ) * ∑ n ∈ Ico 1 (2 ^ m) with Odd n ∧ n ≠ 1 ∧ ¬ n.Prime, (g n : ℝ) ≤
      (2 : ℝ) ^ higmanExponent m :=
  odd_composite_orders_bound_higman_of_local_envelope hm hpowers (fun n hn _ => hmixed n hn)

/-- The uniform odd count envelopes imply the Higman budget for the composite odd orders. -/
theorem odd_composite_orders_bound_higman {m : ℕ} (hm : 27 ≤ m)
    (hpowers : OddPrimePowerCountBound) (hmixed : MixedOddOrderCountBound) :
    (1024 : ℝ) * ∑ n ∈ Ico 1 (2 ^ m) with Odd n ∧ n ≠ 1 ∧ ¬ n.Prime, (g n : ℝ) ≤
      (2 : ℝ) ^ higmanExponent m :=
  odd_composite_orders_bound_higman_of_prime_power_budget hm hpowers.toHigmanBound hmixed

/-- The two odd count envelopes use at most one part in 1024 of the count at `2 ^ m`. -/
theorem odd_composite_orders_bound {m : ℕ} (hm : 27 ≤ m)
    (hpowers : OddPrimePowerCountBound) (hmixed : MixedOddOrderCountBound) :
    1024 * ∑ n ∈ Ico 1 (2 ^ m) with Odd n ∧ n ≠ 1 ∧ ¬ n.Prime, g n ≤ g (2 ^ m) := by
  have h := (odd_composite_orders_bound_higman hm hpowers hmixed).trans
    (higman_lower_bound (by omega))
  exact_mod_cast h

/-- The odd-order allowance at `m` only uses the mixed odd envelope up to that exponent. -/
theorem odd_orders_bound_higman_of_finite_envelope {T m : ℕ} (hm : 27 ≤ m) (hmT : m ≤ T)
    (hpowers : OddPrimePowerHigmanBound) (hmixed : MixedOddOrderCountBoundBelow T) :
    (1024 : ℝ) * ∑ n ∈ Ico 1 (2 ^ m) with Odd n, (g n : ℝ) ≤
      2 * (2 : ℝ) ^ higmanExponent m := by
  classical
  have hsplit : (∑ n ∈ Ico 1 (2 ^ m) with Odd n, (g n : ℝ)) ≤
      (∑ n ∈ Ico 1 (2 ^ m) with n = 1 ∨ n.Prime, (g n : ℝ)) +
      ∑ n ∈ Ico 1 (2 ^ m) with Odd n ∧ n ≠ 1 ∧ ¬ n.Prime, (g n : ℝ) := by
    exact_mod_cast sum_odd_orders_le_prime_one_add_composite m
  have hp := prime_and_one_orders_bound_higman (m := m) (by omega)
  have hc := odd_composite_orders_bound_higman_of_local_envelope hm hpowers (fun n hn hnm =>
    hmixed n hn (hnm.trans_le (Nat.pow_le_pow_right (by decide) hmT)))
  linarith

/-- The two odd count envelopes and the prime and trivial orders use
at most two parts in 1024 of the Higman lower bound. -/
theorem odd_orders_bound_higman_of_prime_power_budget {m : ℕ} (hm : 27 ≤ m)
    (hpowers : OddPrimePowerHigmanBound) (hmixed : MixedOddOrderCountBound) :
    (1024 : ℝ) * ∑ n ∈ Ico 1 (2 ^ m) with Odd n, (g n : ℝ) ≤
      2 * (2 : ℝ) ^ higmanExponent m :=
  odd_orders_bound_higman_of_finite_envelope hm (le_refl m) hpowers (fun n hn _ => hmixed n hn)

/-- The uniform odd count envelopes imply the Higman budget for all odd orders. -/
theorem odd_orders_bound_higman {m : ℕ} (hm : 27 ≤ m)
    (hpowers : OddPrimePowerCountBound) (hmixed : MixedOddOrderCountBound) :
    (1024 : ℝ) * ∑ n ∈ Ico 1 (2 ^ m) with Odd n, (g n : ℝ) ≤
      2 * (2 : ℝ) ^ higmanExponent m :=
  odd_orders_bound_higman_of_prime_power_budget hm hpowers.toHigmanBound hmixed

/-- All odd orders together use at most two parts in 1024 of the count at `2 ^ m`. -/
theorem odd_orders_bound_of_envelopes {m : ℕ} (hm : 27 ≤ m)
    (hpowers : OddPrimePowerCountBound) (hmixed : MixedOddOrderCountBound) :
    1024 * ∑ n ∈ Ico 1 (2 ^ m) with Odd n, g n ≤ 2 * g (2 ^ m) := by
  have h := (odd_orders_bound_higman hm hpowers hmixed).trans
    (mul_le_mul_of_nonneg_left (higman_lower_bound (n := m) (by omega)) (by norm_num : (0 : ℝ) ≤ 2))
  exact_mod_cast h

/-- The odd count envelopes discharge the composite odd input to the finite range. -/
theorem finiteOddCompositeBound_of_envelopes
    (hpowers : OddPrimePowerCountBound) (hmixed : MixedOddOrderCountBound) :
    FiniteOddCompositeBound := by
  intro m hm _
  have h := odd_composite_orders_bound (by omega : 27 ≤ m) hpowers hmixed
  omega

/-- To obtain the finite input through exponent 330, it suffices to prove the
earlier comparisons, the quarter-bit table, the two odd-order envelopes,
and the mixed-even residual bound. -/
theorem finiteCumulative_331_of_prime_power_budget (hearly : FiniteCumulative 49)
    (hU : TwoGroupCounts) (hpowers : OddPrimePowerHigmanBound) (hodd : MixedOddOrderCountBound)
    (hmixed : FiniteMixedEvenResidualBound) : FiniteCumulative 331 := by
  intro m hm11 hm331
  by_cases hm49 : 49 ≤ m
  · apply finite_cumulative_of_residual_bounds hm49 (by omega) hU _ hmixed
    intro k hk _
    have h := (odd_composite_orders_bound_higman_of_prime_power_budget
      (by omega : 27 ≤ k) hpowers hodd).trans (higman_lower_bound (by omega))
    have hNat : 1024 * ∑ n ∈ Ico 1 (2 ^ k) with Odd n ∧ n ≠ 1 ∧ ¬ n.Prime, g n ≤
        g (2 ^ k) := by exact_mod_cast h
    omega
  · exact hearly m hm11 (by omega)

/-- The mixed-even remainder uses the finite budget only below the given
upper endpoint. -/
def FiniteMixedEvenResidualBoundBefore (T : ℕ) : Prop :=
  ∀ m, 49 ≤ m → m < T →
    128 * (∑ n ∈ Ico 1 (2 ^ m) with Even n ∧ oddPart n ≠ 1,
      gWith (fun G => ¬ ((oddPart n).Prime ∧ HasNormalPrime (oddPart n) G)) n) ≤
        finiteMixedEvenNumerator m * g (2 ^ m)

/-- The truncated power table and odd envelope through the last finite
exponent give the comparison up to the chosen endpoint. -/
theorem finiteCumulative_before_of_truncated_power_table_and_finite_odd_envelope
    {M C T : ℕ} (hT : T ≤ 331) (hearly : FiniteCumulative 49)
    (hpower : PowerUpperBound M C) (hC : 64 * C * max 49 M < 2 ^ (max 49 M - 1))
    (hU : TwoGroupCountsBelow (M - 1)) (hpowers : OddPrimePowerHigmanBound)
    (hodd : MixedOddOrderCountBoundBelow (T - 1)) (hmixed : FiniteMixedEvenResidualBoundBefore T) :
    FiniteCumulative T := by
  intro m hm11 hmT
  by_cases hm49 : 49 ≤ m
  · have hm330 : m ≤ 330 := by omega
    have hdyadic := dyadic_powers_lt_of_truncated_counts hU hpower hC hm49 hm330
    have hnormal := finite_mixed_even_normal_prime_bound_of_truncated_counts hU hpower hC hm49 hm330
    refine finite_cumulative_of_residual_budgets hdyadic ?_ hnormal (hmixed m hm49 hmT)
    have hOdd := (odd_orders_bound_higman_of_finite_envelope
      (by omega : 27 ≤ m) (by omega : m ≤ T - 1) hpowers hodd).trans
      (mul_le_mul_of_nonneg_left (higman_lower_bound (n := m) (by omega)) (by norm_num : (0 : ℝ) ≤ 2))
    have hOddNat : 1024 * ∑ n ∈ Ico 1 (2 ^ m) with Odd n, g n ≤ 2 * g (2 ^ m) := by
      exact_mod_cast hOdd
    omega
  · exact hearly m hm11 (by omega)

/-- The mixed-even remainder is used only in the stated finite range. -/
theorem finiteCumulative_before_of_truncated_power_table {M C T : ℕ} (hT : T ≤ 331)
    (hearly : FiniteCumulative 49)
    (hpower : PowerUpperBound M C) (hC : 64 * C * max 49 M < 2 ^ (max 49 M - 1))
    (hU : TwoGroupCountsBelow (M - 1)) (hpowers : OddPrimePowerHigmanBound)
    (hodd : MixedOddOrderCountBound) (hmixed : FiniteMixedEvenResidualBoundBefore T) :
    FiniteCumulative T :=
  finiteCumulative_before_of_truncated_power_table_and_finite_odd_envelope
    hT hearly hpower hC hU hpowers (fun n hn _ => hodd n hn) hmixed

/-- The late finite comparison uses the odd envelope below `2 ^ 330` and the
effective upper bound for the last table-dependent estimates. -/
theorem finiteCumulative_331_of_truncated_power_table_and_finite_odd_envelope {M C : ℕ}
    (hearly : FiniteCumulative 49)
    (hpower : PowerUpperBound M C) (hC : 64 * C * max 49 M < 2 ^ (max 49 M - 1))
    (hU : TwoGroupCountsBelow (M - 1)) (hpowers : OddPrimePowerHigmanBound)
    (hodd : MixedOddOrderCountBoundBelow 330) (hmixed : FiniteMixedEvenResidualBound) :
    FiniteCumulative 331 :=
  finiteCumulative_before_of_truncated_power_table_and_finite_odd_envelope
    le_rfl hearly hpower hC hU hpowers hodd (fun m hm49 hm331 => hmixed m hm49 (by omega))

/-- The effective upper bound supplies both table-dependent estimates above its cutoff. -/
theorem finiteCumulative_331_of_truncated_power_table {M C : ℕ} (hearly : FiniteCumulative 49)
    (hpower : PowerUpperBound M C) (hC : 64 * C * max 49 M < 2 ^ (max 49 M - 1))
    (hU : TwoGroupCountsBelow (M - 1)) (hpowers : OddPrimePowerHigmanBound)
    (hodd : MixedOddOrderCountBound) (hmixed : FiniteMixedEvenResidualBound) :
    FiniteCumulative 331 :=
  finiteCumulative_331_of_truncated_power_table_and_finite_odd_envelope
    hearly hpower hC hU hpowers (fun n hn _ => hodd n hn) hmixed

/-- The uniform prime-power estimate supplies the per-order budget for the finite range. -/
theorem finiteCumulative_331_of_count_envelopes (hearly : FiniteCumulative 49)
    (hU : TwoGroupCounts) (hpowers : OddPrimePowerCountBound) (hodd : MixedOddOrderCountBound)
    (hmixed : FiniteMixedEvenResidualBound) : FiniteCumulative 331 :=
  finiteCumulative_331_of_prime_power_budget hearly hU hpowers.toHigmanBound hodd hmixed

end Erdos1160

/-- info: 'Erdos1160.odd_composite_orders_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.odd_composite_orders_bound

/-- info: 'Erdos1160.finiteCumulative_331_of_count_envelopes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.finiteCumulative_331_of_count_envelopes

/-- info: 'Erdos1160.finiteCumulative_331_of_truncated_power_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.finiteCumulative_331_of_truncated_power_table

/-- info: 'Erdos1160.odd_orders_bound_higman' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.odd_orders_bound_higman

/-- info: 'Erdos1160.odd_orders_bound_of_envelopes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.odd_orders_bound_of_envelopes
