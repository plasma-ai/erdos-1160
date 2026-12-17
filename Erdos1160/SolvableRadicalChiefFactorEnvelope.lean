module

public import Erdos1160.SolvableChiefFactorEnvelope
public import Erdos1160.SolvableRadicalChiefFactorRecurrence

import all Erdos1160.OddExtensionFibers

/-!
# Counting classes with a prescribed family of radical quotients
-/

@[expose] public section

open CategoryTheory Finset

namespace Erdos1160

private theorem radical_quotient_order_dvd {E : FiniteGrp.{0}} {d : ℕ}
    (hd : HasSolvableRadicalQuotientOrder d E) : d ∣ Nat.card E := by
  refine ⟨Nat.card (solvableRadical E), ?_⟩
  exact (solvableRadical E).card_eq_card_quotient_mul_card_subgroup.trans
    (congrArg (· * Nat.card (solvableRadical E)) hd)

private theorem chief_factor_envelope_pos {n : ℕ} (hn : 0 < n) : 0 < chiefFactorEnvelope n := by
  unfold chiefFactorEnvelope chiefFactorWeight
  refine Nat.mul_pos (pow_pos hn _) (Finset.prod_pos fun p hp => ?_)
  exact pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

/-- The envelope propagates the count of a fixed family at one terminal order. -/
theorem mul_gWith_radical_quotient_order_in_le_chiefFactorEnvelope (P : FiniteGrp.{0} → Prop)
    (hP : ∀ E F : FiniteGrp.{0}, (E ≃* F) → (P E ↔ P F))
    {n d : ℕ} (hn : 0 < n) (hd : 0 < d) :
    gWith (HasSolvableRadicalQuotientOrderIn P d) n * chiefFactorEnvelope d ≤
      gWith (fun E => solvableRadical E = ⊥ ∧ P E) d * chiefFactorEnvelope n := by
  let S := gWith (HasSolvableRadicalQuotientOrderIn P d)
  rw [← gWith_radical_quotient_order_in_self P hP d]
  change S n * chiefFactorEnvelope d ≤ S d * chiefFactorEnvelope n
  apply mul_chiefFactorEnvelope_le_of_recurrence S d ?_
    (fun j hj _ => gWith_radical_quotient_order_in_le_sum_chief_factors P hP j d hj) n hn hd
  intro j hj0 hjd
  change (classesWith (HasSolvableRadicalQuotientOrderIn P d) j).ncard = 0
  rw [Set.ncard_eq_zero (classesWith_finite _ j)]
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro _ ⟨E, ⟨hE, horder, _⟩, rfl⟩
  exact (not_le_of_gt hjd) (Nat.le_of_dvd hj0 (hE ▸ radical_quotient_order_dvd horder))

/-- The count at a fixed terminal order reduces to the number of
groups of that order with trivial solvable radical. -/
theorem mul_gWith_radical_quotient_order_le_chiefFactorEnvelope {n d : ℕ} (hn : 0 < n) (hd : 0 < d) :
    gWith (HasSolvableRadicalQuotientOrder d) n * chiefFactorEnvelope d ≤
      gWith (fun E => solvableRadical E = ⊥) d * chiefFactorEnvelope n := by
  simpa only [hasSolvableRadicalQuotientOrderIn_true, and_true] using
    mul_gWith_radical_quotient_order_in_le_chiefFactorEnvelope (fun _ => True) (fun _ _ _ => Iff.rfl) hn hd

/-- Given bounds on the terminal family at each possible order, sum their
contributions to the count of groups of order `n`. -/
theorem gWith_radical_quotient_in_le_sum_chiefFactorEnvelope (P : FiniteGrp.{0} → Prop)
    (hP : ∀ E F : FiniteGrp.{0}, (E ≃* F) → (P E ↔ P F)) (B : ℕ → ℕ)
    (n : ℕ) (hn : 0 < n)
    (hB : ∀ d ∈ n.divisors, gWith (fun E => solvableRadical E = ⊥ ∧ P E) d ≤ B d) :
    gWith (HasSolvableRadicalQuotientIn P) n ≤
      ∑ d ∈ n.divisors, B d * chiefFactorEnvelope n / chiefFactorEnvelope d := by
  classical
  let D := n.divisors
  have hcover : gWith (HasSolvableRadicalQuotientIn P) n ≤
      ∑ d : D, gWith (HasSolvableRadicalQuotientOrderIn P d) n := by
    apply gWith_le_sum_of_cover (HasSolvableRadicalQuotientIn P)
      (fun d : D => HasSolvableRadicalQuotientOrderIn P d) n
    intro E hE hfamily
    let d := Nat.card (E ⧸ solvableRadical E)
    have horder : HasSolvableRadicalQuotientOrder d E := rfl
    have hmem := Nat.mem_divisors.mpr ⟨hE ▸ radical_quotient_order_dvd horder, hn.ne'⟩
    exact ⟨⟨d, hmem⟩, horder, hfamily⟩
  calc
    _ ≤ ∑ d : D, gWith (HasSolvableRadicalQuotientOrderIn P d) n := hcover
    _ = ∑ d ∈ D, gWith (HasSolvableRadicalQuotientOrderIn P d) n :=
      Finset.sum_coe_sort D (fun d => gWith (HasSolvableRadicalQuotientOrderIn P d) n)
    _ ≤ _ := by
      refine sum_le_sum fun d hd => ?_
      have hd0 := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) hn
      apply (Nat.le_div_iff_mul_le (chief_factor_envelope_pos hd0)).mpr
      exact (mul_gWith_radical_quotient_order_in_le_chiefFactorEnvelope P hP hn hd0).trans
        (Nat.mul_le_mul_right _ (hB d hd))

/-- A bound on the groups with trivial radical gives a single uniform
upper bound on all groups. The factor of the order bounds the number
of choices for the divisor giving the terminal order. -/
theorem g_le_mul_chiefFactorEnvelope_of_radical_free_bound (n : ℕ) (hn : 0 < n)
    (hroot : ∀ d ∈ n.divisors, gWith (fun E => solvableRadical E = ⊥) d ≤ chiefFactorEnvelope d) :
    g n ≤ n * chiefFactorEnvelope n := by
  have h := gWith_radical_quotient_in_le_sum_chiefFactorEnvelope (fun _ => True)
    (fun _ _ _ => Iff.rfl) chiefFactorEnvelope n hn
    (fun d hd => by simpa only [and_true] using hroot d hd)
  have hg : gWith (HasSolvableRadicalQuotientIn (fun _ => True)) n = g n := by
    simp [HasSolvableRadicalQuotientIn, gWith, g]
  rw [hg] at h
  calc
    _ ≤ ∑ d ∈ n.divisors, chiefFactorEnvelope d * chiefFactorEnvelope n / chiefFactorEnvelope d := h
    _ = ∑ _ ∈ n.divisors, chiefFactorEnvelope n := by
      refine sum_congr rfl fun d hd => ?_
      have hd0 := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) hn
      exact Nat.mul_div_cancel_left _ (chief_factor_envelope_pos hd0)
    _ = n.divisors.card * chiefFactorEnvelope n := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.card_divisors_le_self n)

end Erdos1160

/-- info: 'Erdos1160.g_le_mul_chiefFactorEnvelope_of_radical_free_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_le_mul_chiefFactorEnvelope_of_radical_free_bound

/-- info: 'Erdos1160.gWith_radical_quotient_in_le_sum_chiefFactorEnvelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_radical_quotient_in_le_sum_chiefFactorEnvelope
