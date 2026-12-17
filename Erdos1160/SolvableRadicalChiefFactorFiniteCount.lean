module

public import Erdos1160.Definitions
public import Erdos1160.SolvableRadicalChiefFactorRecurrence

import Erdos1160.SmallChiefFactorExtensionCount
import Erdos1160.SolvableChiefFactor
import Erdos1160.SolvableChiefFactor

/-!
# Finite counts for a fixed solvable radical quotient

A computable recurrence propagates the count for a given radical quotient
order. Its action bound can use any checked elementary chief factor cost.
-/

@[expose] public section

open Finset

namespace Erdos1160

def radicalChiefDivisors (n : ℕ) : Finset ℕ :=
  n.primeFactors.biUnion fun p => (Icc 1 (padicValNat p n)).image fun r => p ^ r

private theorem radicalChiefDivisors_eq (n : ℕ) :
    radicalChiefDivisors n = n.divisors.filter IsPrimePow := by
  ext d
  simp only [radicalChiefDivisors, mem_biUnion, mem_image, mem_Icc, mem_filter]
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

/-- Bound the number of actions on a chief factor of order `d` by a quotient of order `q`. -/
def refinedRadicalChiefActionCount (d q : ℕ) : ℕ :=
  if d = 2 then 1 else if d = 3 then 2 ^ padicValNat 2 q else q

private theorem prime_power_parameters_eq_prime {p r a : ℕ} (hp : p.Prime) (ha : a.Prime)
    (hr : 0 < r) (h : p ^ r = a) : p = a ∧ r = 1 := by
  have hdvd : p ∣ a := h ▸ dvd_pow_self p hr.ne'
  have hp' := (Nat.prime_dvd_prime_iff_eq hp ha).mp hdvd
  subst p
  exact ⟨rfl, Nat.pow_right_injective ha.one_lt (h.trans (pow_one a).symm)⟩

private theorem refined_radical_chief_factor_bounds (A : FiniteGrp.{0} → Prop) :
    ElementaryChiefFactorQuotientBounds A
      (fun d q => refinedRadicalChiefActionCount d q * d ^ (q.factorization d.minFac + 1).choose 2) := by
  intro p r q hp hr Q hQ _
  let : Fact p.Prime := hp
  by_cases h₂ : p ^ r = 2
  · obtain ⟨hp₂, hr₁⟩ := prime_power_parameters_eq_prime hp.out Nat.prime_two hr h₂
    subst p
    subst r
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have h := gWith_elementary_two_extension_le_of_irreducible_action Q
    rw [hQ] at h
    simpa only [refinedRadicalChiefActionCount, pow_one, ite_true, one_mul,
      Nat.prime_two.minFac_eq] using h
  by_cases h₃ : p ^ r = 3
  · obtain ⟨hp₃, hr₁⟩ := prime_power_parameters_eq_prime hp.out Nat.prime_three hr h₃
    subst p
    subst r
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have h := gWith_elementary_three_extension_le_of_irreducible_action Q
    rw [hQ] at h
    simpa only [refinedRadicalChiefActionCount, pow_one, ite_eq_right (by decide : (3 : ℕ) ≠ 2),
      ite_true, Nat.prime_three.minFac_eq, ← Nat.factorization_def q Nat.prime_two] using h
  have h := gWith_elementary_abelian_extension_le_of_irreducible_action p r Q
  rw [hQ] at h
  simpa only [refinedRadicalChiefActionCount, ite_eq_right h₂, ite_eq_right h₃, hp.out.pow_minFac hr.ne', pow_mul]
    using h

private theorem radical_quotient_le_sum_of_cost (cost : ℕ → ℕ → ℕ) (n d : ℕ)
    (hdn : d < n)
    (hcost : ElementaryChiefFactorQuotientBounds (HasSolvableRadicalQuotientOrder d)
      (fun k q => cost k q * k ^ (q.factorization k.minFac + 1).choose 2)) :
    gWith (HasSolvableRadicalQuotientOrder d) n ≤
      ∑ k ∈ n.divisors.filter IsPrimePow,
        let q := n / k
        gWith (HasSolvableRadicalQuotientOrder d) q *
          (cost k q * k ^ (q.factorization k.minFac + 1).choose 2) := by
  refine gWith_le_sum_elementary_chief_factors_of_fixed_bounds _ _ _
    hcost n (by omega) ?_
  intro E hE hterminal
  let R := solvableRadical E
  change Nat.card (E ⧸ R) = d at hterminal
  have hRne : R ≠ ⊥ := by
    intro hR
    have hcard : Nat.card R = 1 := by rw [hR, Subgroup.card_bot]
    have hprod := R.card_eq_card_quotient_mul_card_subgroup
    rw [hcard, mul_one, hE, hterminal] at hprod
    omega
  obtain ⟨N, p, r, hN, hNR, _, hmin, hp, hr, hcard, he⟩ :=
    exists_minimal_normal_elementary_abelian R hRne
  let : N.Normal := hN
  let : Group.IsSolvable N := Group.isSolvable_of_isSolvable_injective
    (f := Subgroup.inclusion hNR) (Subgroup.inclusion_injective hNR)
  have hterminal' : HasSolvableRadicalQuotientOrder d (FiniteGrp.of (E ⧸ N)) :=
    (Nat.card_congr (quotientSolvableRadicalEquiv N).toEquiv).trans hterminal
  exact ⟨N, p, r, hN, hp, hr, hcard, he, hmin, hterminal'⟩

private theorem radical_quotient_count_zero {n d : ℕ} (hd : ¬ d ∣ n) :
    gWith (HasSolvableRadicalQuotientOrder d) n = 0 := by
  change (classesWith (HasSolvableRadicalQuotientOrder d) n).ncard = 0
  rw [Set.ncard_eq_zero (classesWith_finite _ n)]
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro _ ⟨E, ⟨hE, hQ⟩, rfl⟩
  let R := solvableRadical E
  have hprod := R.card_eq_card_quotient_mul_card_subgroup
  change Nat.card (E ⧸ R) = d at hQ
  exact hd ⟨Nat.card R, by rw [← hE, hprod, hQ]⟩

/-- The number of lifts per terminal quotient, computed using bounds on
the actions on each elementary abelian chief factor. -/
def radicalChiefLiftMultiplier (cost : ℕ → ℕ → ℕ) (d : ℕ) : ℕ → ℕ → ℕ
  | 0, n => if n = d then 1 else 0
  | fuel + 1, n =>
      if n = d then 1 else if d ∣ n then
        ∑ k ∈ radicalChiefDivisors n,
          let q := n / k
          radicalChiefLiftMultiplier cost d fuel q *
            (cost k q * k ^ (padicValNat k.minFac q + 1).choose 2)
      else 0

/-- A computable recurrence bounds the lifts of each terminal class. -/
theorem gWith_radical_quotient_le_chief_lift_multiplier (cost : ℕ → ℕ → ℕ)
    (d fuel n : ℕ)
    (hcost : ElementaryChiefFactorQuotientBounds (HasSolvableRadicalQuotientOrder d)
      (fun k q => cost k q * k ^ (q.factorization k.minFac + 1).choose 2))
    (hn : 0 < n) (hbound : n ≤ 2 ^ fuel * d) :
    gWith (HasSolvableRadicalQuotientOrder d) n ≤
      gWith (HasSolvableRadicalQuotientOrder d) d * radicalChiefLiftMultiplier cost d fuel n := by
  induction fuel generalizing n with
  | zero =>
    by_cases hnd : n = d
    · subst n
      simp [radicalChiefLiftMultiplier]
    have hndvd : ¬ d ∣ n := by
      intro hdiv
      have hle : n ≤ d := by simpa only [pow_zero, one_mul] using hbound
      exact hnd (Nat.le_antisymm hle (Nat.le_of_dvd hn hdiv))
    rw [radical_quotient_count_zero hndvd]
    exact Nat.zero_le _
  | succ fuel ih =>
    by_cases hnd : n = d
    · subst n
      simp [radicalChiefLiftMultiplier]
    by_cases hdiv : d ∣ n
    · have hdn : d < n := lt_of_le_of_ne (Nat.le_of_dvd hn hdiv) (fun h => hnd h.symm)
      have hrec := radical_quotient_le_sum_of_cost cost n d hdn hcost
      rw [← radicalChiefDivisors_eq] at hrec
      rw [radicalChiefLiftMultiplier, ite_eq_right hnd, ite_eq_left hdiv, Finset.mul_sum]
      refine hrec.trans (sum_le_sum fun k hk => ?_)
      rw [radicalChiefDivisors_eq] at hk
      obtain ⟨hkdiv, hkprime⟩ := mem_filter.mp hk
      have hk1 := hkprime.one_lt
      have hkn := Nat.dvd_of_mem_divisors hkdiv
      have hq : 0 < n / k := Nat.div_pos (Nat.le_of_dvd hn hkn) (by omega)
      have hqbound : n / k ≤ 2 ^ fuel * d := by
        apply Nat.div_le_of_le_mul
        calc
          n ≤ 2 ^ (fuel + 1) * d := hbound
          _ = 2 * (2 ^ fuel * d) := by rw [pow_succ', mul_assoc]
          _ ≤ k * (2 ^ fuel * d) := Nat.mul_le_mul_right _ (by omega)
      dsimp only
      rw [Nat.factorization_def (n / k) (Nat.minFac_prime hk1.ne')]
      exact (Nat.mul_le_mul_right _ (ih (n / k) hq hqbound)).trans_eq (Nat.mul_assoc _ _ _)
    · rw [radical_quotient_count_zero hdiv]
      exact Nat.zero_le _

/-- The number of lifts of a radical quotient with the refined action bounds
for chief factors of prime orders two and three. -/
abbrev refinedRadicalChiefLiftMultiplier (d fuel n : ℕ) : ℕ :=
  radicalChiefLiftMultiplier refinedRadicalChiefActionCount d fuel n

/-- A bound on the number of terminal groups gives a bound on the lift family. -/
theorem gWith_radical_quotient_le_of_refined_terminal_cap (d fuel n B M : ℕ)
    (hn : 0 < n) (hB : g d ≤ B) (hd : n ≤ 2 ^ fuel * d)
    (hM : refinedRadicalChiefLiftMultiplier d fuel n = M) :
    gWith (HasSolvableRadicalQuotientOrder d) n ≤ B * M := by
  have h := gWith_radical_quotient_le_chief_lift_multiplier refinedRadicalChiefActionCount
    d fuel n (refined_radical_chief_factor_bounds _) hn hd
  rw [show radicalChiefLiftMultiplier refinedRadicalChiefActionCount d fuel n = M from hM,
    gWith_radical_quotient_order_self] at h
  have hsub : gWith (fun E => solvableRadical E = ⊥) d ≤ g d :=
    Set.ncard_le_ncard (Set.image_mono fun _ hE => hE.1) (classes_finite d)
  exact h.trans (Nat.mul_le_mul_right _ (hsub.trans hB))

end Erdos1160

/--
info: 'Erdos1160.gWith_radical_quotient_le_of_refined_terminal_cap' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_radical_quotient_le_of_refined_terminal_cap
