module

public import Erdos1160.SolvableChiefCubic
public import Erdos1160.SolvableRadicalChiefFactorRecurrence
import Erdos1160.OddThreeCoreSquareRemainder
import Erdos1160.SmallChiefFactorExtensionCount
import Erdos1160.SmallValues
import Erdos1160.SolvableChiefFactor
import all Erdos1160.CumulativeElevenSolvableChiefFactorCounts
import all Erdos1160.SolvableChiefCubic

/-!
# A cubic bound with arbitrary quotients by the solvable radical

The quotient by the solvable radical stays fixed when we remove a chief
factor inside the radical. This gives a recurrence for the classes with
quotient in any prescribed family. At each order the elementary abelian
extensions use at most three quarters of the bound. The remaining quarter
pays for groups with trivial solvable radical.
-/

@[expose] public section

open Finset

namespace Erdos1160

theorem restricted_count_le (A : FiniteGrp.{0} → Prop) (n : ℕ) : gWith A n ≤ g n := by
  apply Set.ncard_le_ncard _ (classes_finite n)
  exact Set.image_mono fun _ h => h.1

private theorem refined_quotient_bounds (A : FiniteGrp.{0} → Prop) :
    ElementaryChiefFactorQuotientBounds A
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
    simpa only [refinedChiefActionCount, pow_one, ite_true, one_mul,
      Nat.prime_two.minFac_eq] using h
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
  simpa only [refinedChiefActionCount, ite_eq_right h2, ite_eq_right h3,
    hp.out.pow_minFac hr.ne', pow_mul]
    using h

private theorem count_with_radical_quotient_le (P : FiniteGrp.{0} → Prop)
    (hP : ∀ E F : FiniteGrp.{0}, (E ≃* F) → (P E ↔ P F)) (t : ℕ) (ht : 0 < t) :
    gWith (HasSolvableRadicalQuotientIn P) t ≤
      gWith (fun G => solvableRadical G = ⊥ ∧ P G) t +
        ∑ d ∈ t.divisors.filter IsPrimePow,
          let q := t / d
          gWith (HasSolvableRadicalQuotientIn P) q *
            (refinedChiefActionCount d q * d ^ (q.factorization d.minFac + 1).choose 2) := by
  let A := HasSolvableRadicalQuotientIn P
  let B (G : FiniteGrp.{0}) := A G ∧ solvableRadical G ≠ ⊥
  rw [← gWith_radical_quotient_order_in_self P hP]
  refine (gWith_le_add_of_order_cover (Q := HasSolvableRadicalQuotientOrderIn P t)
    (R := B) ?_).trans (Nat.add_le_add_left ?_ _)
  · intro E hE h
    by_cases hR : solvableRadical E = ⊥
    · refine Or.inl ⟨?_, h⟩
      have hc := (solvableRadical E).card_eq_card_quotient_mul_card_subgroup
      rw [hR, Subgroup.card_bot, mul_one, hE] at hc
      unfold HasSolvableRadicalQuotientOrder
      rw [hR, hc.symm]
    · exact Or.inr ⟨h, hR⟩
  apply gWith_le_sum_elementary_chief_factors_of_fixed_bounds B A _ (refined_quotient_bounds A) t ht
  rintro E _ ⟨hE, hR⟩
  obtain ⟨N, p, r, hN, hNR, _, hmin, hp, hr, hcard, he⟩ :=
    exists_minimal_normal_elementary_abelian (solvableRadical E) hR
  let : N.Normal := hN
  let : Group.IsSolvable N := Group.isSolvable_of_isSolvable_injective
    (f := Subgroup.inclusion hNR) (Subgroup.inclusion_injective hNR)
  let Q := FiniteGrp.of (E ⧸ N)
  let T := FiniteGrp.of (Q ⧸ solvableRadical Q)
  let U := FiniteGrp.of (E ⧸ solvableRadical E)
  let e : T ≃* U := quotientSolvableRadicalEquiv N
  exact ⟨N, p, r, hN, hp, hr, hcard, he, hmin, (hP T U e).mpr hE⟩

/-- The cubic bound applies to any family of radical quotients whose
contribution at each divisor is at most a quarter of the bound there. -/
theorem radical_quotient_count_le_log_cubic (P : FiniteGrp.{0} → Prop)
    (hP : ∀ E F : FiniteGrp.{0}, (E ≃* F) → (P E ↔ P F)) {n : ℕ} (hn : 0 < n)
    (hc : ∀ d, d ∣ n → 1 < d →
      (gWith (fun G => solvableRadical G = ⊥ ∧ P G) d : ℝ) ≤
        (d : ℝ) ^ 2 * 2 ^ chiefCubic (d.factorization 2) (oddOrderThreeMass d)
          (oddOrderOtherMass (oddPart d)) / 4) :
    (gWith (HasSolvableRadicalQuotientIn P) n : ℝ) ≤ (2 : ℝ) ^ (2 * Real.logb 2 n +
      chiefCubic (n.factorization 2) (oddOrderThreeMass n) (oddOrderOtherMass (oddPart n))) := by
  apply count_le_log_cubic_of_recurrence _ ((restricted_count_le _ 1).trans_eq g_one) hn
  intro t hd ht
  have h := (Nat.cast_le (α := ℝ)).mpr (count_with_radical_quotient_le P hP t (by omega))
  simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_mul] at h ⊢
  exact h.trans (add_le_add (hc t hd ht) le_rfl)

end Erdos1160
