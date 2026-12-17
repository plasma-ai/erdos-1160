module

public import Erdos1160.SolvableRadicalChiefFactorFiniteCount
import all Erdos1160.SolvableRadicalChiefFactorFiniteCount
import Erdos1160.SolvableChiefFactor
import Erdos1160.ProperSimpleFactorReduction

public section

open Finset
namespace Erdos1160

private theorem radical_quotient_in_le_sum_of_cost (P : FiniteGrp.{0} → Prop)
    (hP : ∀ E F : FiniteGrp.{0}, (E ≃* F) → (P E ↔ P F)) (cost : ℕ → ℕ → ℕ) (n d : ℕ)
    (hdn : d < n)
    (hcost : ElementaryChiefFactorQuotientBounds (HasSolvableRadicalQuotientOrderIn P d)
      (fun k q => cost k q * k ^ (q.factorization k.minFac + 1).choose 2)) :
    gWith (HasSolvableRadicalQuotientOrderIn P d) n ≤
      ∑ k ∈ n.divisors.filter IsPrimePow,
        let q := n / k
        gWith (HasSolvableRadicalQuotientOrderIn P d) q *
          (cost k q * k ^ (q.factorization k.minFac + 1).choose 2) := by
  refine gWith_le_sum_elementary_chief_factors_of_fixed_bounds _ _ _
    hcost n (by omega) ?_
  rintro E hE ⟨hterminal, hfamily⟩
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
  let Q := FiniteGrp.of (E ⧸ N)
  let T := FiniteGrp.of (Q ⧸ solvableRadical Q)
  let U := FiniteGrp.of (E ⧸ R)
  let e : T ≃* U := quotientSolvableRadicalEquiv N
  have hterminal' : HasSolvableRadicalQuotientOrderIn P d Q :=
    ⟨(Nat.card_congr e.toEquiv).trans hterminal, (hP T U e).mpr hfamily⟩
  exact ⟨N, p, r, hN, hp, hr, hcard, he, hmin, hterminal'⟩

theorem gWith_radical_quotient_in_le_chief_lift_multiplier (P : FiniteGrp.{0} → Prop)
    (hP : ∀ E F : FiniteGrp.{0}, (E ≃* F) → (P E ↔ P F)) (cost : ℕ → ℕ → ℕ)
    (d fuel n : ℕ)
    (hcost : ElementaryChiefFactorQuotientBounds (HasSolvableRadicalQuotientOrderIn P d)
      (fun k q => cost k q * k ^ (q.factorization k.minFac + 1).choose 2))
    (hn : 0 < n) (hbound : n ≤ 2 ^ fuel * d) :
    gWith (HasSolvableRadicalQuotientOrderIn P d) n ≤
      gWith (HasSolvableRadicalQuotientOrderIn P d) d * radicalChiefLiftMultiplier cost d fuel n := by
  have hz {m : ℕ} (hh : ¬ d ∣ m) : gWith (HasSolvableRadicalQuotientOrderIn P d) m = 0 :=
    Nat.eq_zero_of_le_zero ((Higman.gWith_le_of_order_cover (fun _ _ h => h.1)).trans (radical_quotient_count_zero hh).le)
  induction fuel generalizing n with
  | zero =>
    by_cases hnd : n = d
    · subst n
      simp [radicalChiefLiftMultiplier]
    have hndvd : ¬ d ∣ n := by
      intro hdiv
      have hle : n ≤ d := by simpa only [pow_zero, one_mul] using hbound
      exact hnd (Nat.le_antisymm hle (Nat.le_of_dvd hn hdiv))
    rw [hz hndvd]
    exact Nat.zero_le _
  | succ fuel ih =>
    by_cases hnd : n = d
    · subst n
      simp [radicalChiefLiftMultiplier]
    by_cases hdiv : d ∣ n
    · have hdn : d < n := lt_of_le_of_ne (Nat.le_of_dvd hn hdiv) (fun h => hnd h.symm)
      have hrec := radical_quotient_in_le_sum_of_cost P hP cost n d hdn hcost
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
    · rw [hz hdiv]
      exact Nat.zero_le _

end Erdos1160
