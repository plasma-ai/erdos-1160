module

public import Erdos1160.SolvableChiefFactorRecurrence
public import Erdos1160.SolvableRadicalQuotient

import Erdos1160.SolvableChiefFactor

/-!
# Group counts by the solvable radical quotient

A chief factor inside the solvable radical preserves the quotient by the
radical up to isomorphism. Count its irreducible extensions over the
quotient classes with the prescribed terminal order and family.
-/

@[expose] public section

open CategoryTheory Finset

namespace Erdos1160

/-- The quotient by the solvable radical has order `d`. -/
def HasSolvableRadicalQuotientOrder (d : ℕ) (E : FiniteGrp.{0}) : Prop :=
  Nat.card (E ⧸ solvableRadical E) = d

/-- The quotient by the solvable radical belongs to the family `P`. -/
def HasSolvableRadicalQuotientIn (P : FiniteGrp.{0} → Prop) (E : FiniteGrp.{0}) : Prop :=
  P (FiniteGrp.of (E ⧸ solvableRadical E))

/-- The quotient by the solvable radical has order `d` and belongs to `P`. -/
def HasSolvableRadicalQuotientOrderIn (P : FiniteGrp.{0} → Prop) (d : ℕ)
    (E : FiniteGrp.{0}) : Prop :=
  HasSolvableRadicalQuotientOrder d E ∧ HasSolvableRadicalQuotientIn P E

/-- The unrestricted terminal family records only the radical quotient order. -/
theorem hasSolvableRadicalQuotientOrderIn_true (d : ℕ) :
    HasSolvableRadicalQuotientOrderIn (fun _ => True) d = HasSolvableRadicalQuotientOrder d := by
  funext E
  exact and_true _

/-- At the order of the radical quotient, the family count is the count of
groups in that family with trivial solvable radical. -/
theorem gWith_radical_quotient_order_in_self (P : FiniteGrp.{0} → Prop)
    (hP : ∀ E F : FiniteGrp.{0}, (E ≃* F) → (P E ↔ P F)) (d : ℕ) :
    gWith (HasSolvableRadicalQuotientOrderIn P d) d =
      gWith (fun E => solvableRadical E = ⊥ ∧ P E) d := by
  have horders : {E : FiniteGrp.{0} | Nat.card E = d ∧ HasSolvableRadicalQuotientOrderIn P d E} =
      {E : FiniteGrp.{0} | Nat.card E = d ∧ solvableRadical E = ⊥ ∧ P E} := by
    ext E
    let R := solvableRadical E
    let Q := FiniteGrp.of (E ⧸ R)
    have hprod := R.card_eq_card_quotient_mul_card_subgroup
    have equiv_of_bot (hR : R = ⊥) : Q ≃* E :=
      (QuotientGroup.quotientMulEquivOfEq hR).trans QuotientGroup.quotientBot
    constructor
    · rintro ⟨hE, hQ, hPQ⟩
      change Nat.card (E ⧸ R) = d at hQ
      have hcard : Nat.card R = 1 := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < Nat.card (E ⧸ R) from Nat.card_pos)
        rw [mul_one, ← hprod, hE, hQ]
      have hR := R.eq_bot_of_card_eq hcard
      exact ⟨hE, hR, (hP Q E (equiv_of_bot hR)).mp hPQ⟩
    · rintro ⟨hE, hR, hPE⟩
      let e := equiv_of_bot hR
      exact ⟨hE, (Nat.card_congr e.toEquiv).trans hE, (hP Q E e).mpr hPE⟩
  unfold gWith
  rw [horders]

/-- Groups whose radical quotient has the full group order have trivial
solvable radical. -/
theorem gWith_radical_quotient_order_self (d : ℕ) :
    gWith (HasSolvableRadicalQuotientOrder d) d =
      gWith (fun E => solvableRadical E = ⊥) d := by
  simpa only [hasSolvableRadicalQuotientOrderIn_true, and_true] using
    gWith_radical_quotient_order_in_self (fun _ => True) (fun _ _ _ => Iff.rfl) d

/-- Stripping an elementary abelian chief factor inside the solvable radical
preserves the order and family of the radical quotient. -/
theorem gWith_radical_quotient_order_in_le_sum_chief_factors (P : FiniteGrp.{0} → Prop)
    (hP : ∀ E F : FiniteGrp.{0}, (E ≃* F) → (P E ↔ P F)) (n d : ℕ) (hdn : d < n) :
    gWith (HasSolvableRadicalQuotientOrderIn P d) n ≤
      ∑ k ∈ n.divisors.filter IsPrimePow,
        let q := n / k
        gWith (HasSolvableRadicalQuotientOrderIn P d) q * (q * k ^ (q.factorization k.minFac + 1).choose 2) := by
  refine gWith_le_sum_elementary_chief_factors_of_cover _ _ n (by omega) ?_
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

/-- Strip an elementary abelian chief factor inside the solvable radical
while fixing the order of the radical quotient. -/
theorem gWith_radical_quotient_order_le_sum_chief_factors (n d : ℕ) (hdn : d < n) :
    gWith (HasSolvableRadicalQuotientOrder d) n ≤
      ∑ k ∈ n.divisors.filter IsPrimePow,
        let q := n / k
        gWith (HasSolvableRadicalQuotientOrder d) q * (q * k ^ (q.factorization k.minFac + 1).choose 2) := by
  simpa only [hasSolvableRadicalQuotientOrderIn_true, and_true] using
    gWith_radical_quotient_order_in_le_sum_chief_factors (fun _ => True) (fun _ _ _ => Iff.rfl) n d hdn

end Erdos1160

/-- info: 'Erdos1160.gWith_radical_quotient_order_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_radical_quotient_order_self

/-- info: 'Erdos1160.gWith_radical_quotient_order_le_sum_chief_factors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_radical_quotient_order_le_sum_chief_factors

/-- info: 'Erdos1160.gWith_radical_quotient_order_in_le_sum_chief_factors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_radical_quotient_order_in_le_sum_chief_factors
