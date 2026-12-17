module

public import Erdos1160.SolvableChiefFactorRecurrence

import Erdos1160.SmallChiefFactorExtensionCount
import Erdos1160.SmallValues

/-!
# Solvable group counts at the remaining orders in the eleventh upper half

Evaluate the chief-factor recurrence by enumerating powers of the primes
in each group order. Every recursive quotient has at most half the order, so fuel bounded
by the binary exponent suffices. At chief factor orders two and three, use
the sharper action counts for cyclic kernels.
-/

@[expose] public section

open Finset

namespace Erdos1160

private def solvableChiefDivisors (n : ℕ) : Finset ℕ :=
  n.primeFactors.biUnion fun p => (Icc 1 (padicValNat p n)).image fun r => p ^ r

private theorem solvableChiefDivisors_eq (n : ℕ) :
    solvableChiefDivisors n = n.divisors.filter IsPrimePow := by
  ext d
  simp only [solvableChiefDivisors, mem_biUnion, mem_image, mem_Icc, mem_filter]
  constructor
  · rintro ⟨p, hp, r, ⟨hr, hvaluation⟩, rfl⟩
    obtain ⟨hp', _, hn⟩ := Nat.mem_primeFactors.mp hp
    have hdvd := (hp'.pow_dvd_iff_le_factorization hn).mpr (by
      simpa only [Nat.factorization_def n hp'] using hvaluation)
    exact ⟨Nat.mem_divisors.mpr ⟨hdvd, hn⟩,
      (isPrimePow_nat_iff _).mpr ⟨p, r, hp', by omega, rfl⟩⟩
  · rintro ⟨hd, hdprime⟩
    obtain ⟨p, r, hp, hr, rfl⟩ := (isPrimePow_nat_iff _).mp hdprime
    obtain ⟨hdvd, hn⟩ := Nat.mem_divisors.mp hd
    have hpmem : p ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, (dvd_pow_self p hr.ne').trans hdvd, hn⟩
    have hvaluation := (hp.pow_dvd_iff_le_factorization hn).mp hdvd
    rw [Nat.factorization_def n hp] at hvaluation
    exact ⟨p, hpmem, r, ⟨by omega, hvaluation⟩, rfl⟩

private def solvableChiefCountTable (actions : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | fuel + 1, n =>
      if n = 1 then 1 else
        ∑ d ∈ solvableChiefDivisors n,
          let q := n / d
          solvableChiefCountTable actions fuel q *
            (actions d q * d ^ (padicValNat d.minFac q + 1).choose 2)

private theorem gWith_solvable_one_le : gWith (fun E => Group.IsSolvable E) 1 ≤ 1 := by
  have h : gWith (fun E => Group.IsSolvable E) 1 ≤ g 1 :=
    Set.ncard_le_ncard (Set.image_mono fun _ hE => hE.1) (classes_finite 1)
  simpa only [g_one] using h

private theorem gWith_solvable_le_chief_count_table (actions : ℕ → ℕ → ℕ)
    (hrecurrence : ∀ n : ℕ, 1 < n →
      gWith (fun E => Group.IsSolvable E) n ≤ ∑ d ∈ n.divisors.filter IsPrimePow,
        let q := n / d
        gWith (fun E => Group.IsSolvable E) q * (actions d q * d ^ (q.factorization d.minFac + 1).choose 2))
    (fuel n : ℕ) (hn : 0 < n) (hbound : n ≤ 2 ^ fuel) :
    gWith (fun E => Group.IsSolvable E) n ≤ solvableChiefCountTable actions fuel n := by
  induction fuel generalizing n with
  | zero =>
    rw [pow_zero] at hbound
    have hn1 : n = 1 := by omega
    subst n
    exact gWith_solvable_one_le
  | succ fuel ih =>
    by_cases h1 : n = 1
    · subst n
      rw [solvableChiefCountTable, ite_eq_left rfl]
      exact gWith_solvable_one_le
    have hrec := hrecurrence n (by omega)
    rw [← solvableChiefDivisors_eq] at hrec
    rw [solvableChiefCountTable, ite_eq_right h1]
    refine hrec.trans (sum_le_sum fun d hd => ?_)
    rw [solvableChiefDivisors_eq] at hd
    obtain ⟨hddiv, hdprime⟩ := mem_filter.mp hd
    have hd1 := hdprime.one_lt
    have hdiv := Nat.dvd_of_mem_divisors hddiv
    have hq : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hdiv) (by omega)
    have hqbound : n / d ≤ 2 ^ fuel := by
      apply Nat.div_le_of_le_mul
      calc
        n ≤ 2 ^ (fuel + 1) := hbound
        _ = 2 * 2 ^ fuel := pow_succ' _ _
        _ ≤ d * 2 ^ fuel := Nat.mul_le_mul_right _ (by omega)
    dsimp only
    rw [Nat.factorization_def (n / d) (Nat.minFac_prime hd1.ne')]
    exact Nat.mul_le_mul_right _ (ih (n / d) hq hqbound)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem solvable_chief_count_table_four_orders :
    solvableChiefCountTable (fun _ q => q) 11 1040 = 34305435126930 ∧
    solvableChiefCountTable (fun _ q => q) 11 1260 = 364401661390 ∧
    solvableChiefCountTable (fun _ q => q) 11 1560 = 4872415452782 ∧
    solvableChiefCountTable (fun _ q => q) 11 1980 = 2663254286470 := by
  decide +kernel

/-- The solvable class count at order 1040. -/
theorem gWith_solvable_order1040_le : gWith (fun E => Group.IsSolvable E) 1040 ≤ 34305435126930 :=
  (gWith_solvable_le_chief_count_table (fun _ q => q) gWith_solvable_le_sum_chief_factors
    11 1040 (by decide) (by decide)).trans_eq
    solvable_chief_count_table_four_orders.1

/-- The solvable class count at order 1260. -/
theorem gWith_solvable_order1260_le : gWith (fun E => Group.IsSolvable E) 1260 ≤ 364401661390 :=
  (gWith_solvable_le_chief_count_table (fun _ q => q) gWith_solvable_le_sum_chief_factors
    11 1260 (by decide) (by decide)).trans_eq
    solvable_chief_count_table_four_orders.2.1

/-- The solvable class count at order 1560. -/
theorem gWith_solvable_order1560_le : gWith (fun E => Group.IsSolvable E) 1560 ≤ 4872415452782 :=
  (gWith_solvable_le_chief_count_table (fun _ q => q) gWith_solvable_le_sum_chief_factors
    11 1560 (by decide) (by decide)).trans_eq
    solvable_chief_count_table_four_orders.2.2.1

/-- The solvable class count at order 1980. -/
theorem gWith_solvable_order1980_le : gWith (fun E => Group.IsSolvable E) 1980 ≤ 2663254286470 :=
  (gWith_solvable_le_chief_count_table (fun _ q => q) gWith_solvable_le_sum_chief_factors
    11 1980 (by decide) (by decide)).trans_eq
    solvable_chief_count_table_four_orders.2.2.2

/-- The four orders contribute their bounded solvable subtotal plus the
remaining nonsolvable subtotal. -/
theorem g_eleven_four_orders_le_of_nonsolvable_bound (B : ℕ)
    (hB : gWith (fun E => ¬ Group.IsSolvable E) 1040 + gWith (fun E => ¬ Group.IsSolvable E) 1260 +
      gWith (fun E => ¬ Group.IsSolvable E) 1560 + gWith (fun E => ¬ Group.IsSolvable E) 1980 ≤ B) :
    g 1040 + g 1260 + g 1560 + g 1980 ≤ 42205506527572 + B := by
  rw [g_eq_solvable_add_nonsolvable 1040, g_eq_solvable_add_nonsolvable 1260,
    g_eq_solvable_add_nonsolvable 1560, g_eq_solvable_add_nonsolvable 1980]
  have h1040 := gWith_solvable_order1040_le
  have h1260 := gWith_solvable_order1260_le
  have h1560 := gWith_solvable_order1560_le
  have h1980 := gWith_solvable_order1980_le
  omega

private def refinedChiefActionCount (d q : ℕ) : ℕ :=
  if d = 2 then 1 else if d = 3 then 2 ^ padicValNat 2 q else q

private theorem prime_power_parameters_eq_prime {p r a : ℕ} (hp : p.Prime) (ha : a.Prime)
    (hr : 0 < r) (h : p ^ r = a) : p = a ∧ r = 1 := by
  have hdvd : p ∣ a := h ▸ dvd_pow_self p hr.ne'
  have hp' := (Nat.prime_dvd_prime_iff_eq hp ha).mp hdvd
  subst p
  exact ⟨rfl, Nat.pow_right_injective ha.one_lt (h.trans (pow_one a).symm)⟩

private theorem refinedChiefFactorQuotientBounds :
    ElementaryChiefFactorQuotientBounds (fun Q => Group.IsSolvable Q)
      (fun d q => refinedChiefActionCount d q * d ^ (q.factorization d.minFac + 1).choose 2) := by
  intro p r q hp hr Q hQ _
  let : Fact p.Prime := hp
  by_cases h2 : p ^ r = 2
  · obtain ⟨hp2, hr1⟩ := prime_power_parameters_eq_prime hp.out Nat.prime_two hr h2
    subst p
    subst r
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have h := gWith_elementary_two_extension_le_of_irreducible_action Q
    rw [hQ] at h
    simpa only [refinedChiefActionCount, pow_one, ite_true, one_mul, Nat.prime_two.minFac_eq] using h
  by_cases h3 : p ^ r = 3
  · obtain ⟨hp3, hr1⟩ := prime_power_parameters_eq_prime hp.out Nat.prime_three hr h3
    subst p
    subst r
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have h := gWith_elementary_three_extension_le_of_irreducible_action Q
    rw [hQ] at h
    simpa only [refinedChiefActionCount, pow_one, ite_eq_right (by decide : (3 : ℕ) ≠ 2), ite_true,
      Nat.prime_three.minFac_eq, ← Nat.factorization_def q Nat.prime_two] using h
  have h := gWith_elementary_abelian_extension_le_of_irreducible_action p r Q
  rw [hQ] at h
  simpa only [refinedChiefActionCount, ite_eq_right h2, ite_eq_right h3, hp.out.pow_minFac hr.ne', pow_mul]
    using h

private theorem gWith_solvable_le_sum_refined_chief_factors (n : ℕ) (hn : 1 < n) :
    gWith (fun E => Group.IsSolvable E) n ≤ ∑ d ∈ n.divisors.filter IsPrimePow,
      let q := n / d
      gWith (fun E => Group.IsSolvable E) q *
        (refinedChiefActionCount d q * d ^ (q.factorization d.minFac + 1).choose 2) :=
  gWith_solvable_le_sum_chief_factors_of_fixed_bounds _ refinedChiefFactorQuotientBounds n hn

def refinedElevenOrdersList : List ℕ :=
  [1040, 1260, 1440, 1512, 1560, 1620, 1680, 1800, 1980, 2016]

/-- The orders covered by the refined solvable subtotal. -/
def refinedElevenSolvableOrders : Finset ℕ := refinedElevenOrdersList.toFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem refinedElevenCountTable_values :
    refinedElevenOrdersList.map (solvableChiefCountTable refinedChiefActionCount 11) =
      [122758930, 13935202, 21950527809873, 1824611232, 21635502,
        88491406544, 10047531004, 5422834110, 22770026, 24860767795337] := by
  decide +kernel

private theorem refinedElevenOrders_bounds :
    ∀ n ∈ refinedElevenSolvableOrders, 0 < n ∧ n ≤ 2 ^ 11 := by
  decide +kernel

/-- The refined solvable subtotal for the ten remaining orders. -/
theorem cumulative_eleven_refined_solvable_subtotal_le :
    (∑ n ∈ refinedElevenSolvableOrders, gWith (fun E => Group.IsSolvable E) n) ≤ 46917263087760 := by
  calc
    _ ≤ ∑ n ∈ refinedElevenSolvableOrders, solvableChiefCountTable refinedChiefActionCount 11 n := by
      refine sum_le_sum fun n hn => ?_
      have h := refinedElevenOrders_bounds n hn
      exact gWith_solvable_le_chief_count_table refinedChiefActionCount
        gWith_solvable_le_sum_refined_chief_factors 11 n h.1 h.2
    _ = _ := by
      rw [refinedElevenSolvableOrders, List.sum_toFinset _ (by decide : refinedElevenOrdersList.Nodup),
        refinedElevenCountTable_values]
      decide +kernel

end Erdos1160

/-- info: 'Erdos1160.g_eleven_four_orders_le_of_nonsolvable_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_eleven_four_orders_le_of_nonsolvable_bound

/-- info: 'Erdos1160.cumulative_eleven_refined_solvable_subtotal_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.cumulative_eleven_refined_solvable_subtotal_le
