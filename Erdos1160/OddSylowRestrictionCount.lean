module

public import Erdos1160.SolvableOddActionRepresentatives
public import Erdos1160.SylowActionCount

import Mathlib.GroupTheory.Nilpotent

/-!
# Homomorphism counts after fixing a Sylow two restriction

One representative and one conjugating element record the restriction at
each odd prime. Together with the fixed binary restriction, those choices
determine the entire action.
-/

@[expose] public section

open Finset

namespace Erdos1160

private theorem card_hom_from_solvable_odd_le {H A : Type} [Group H] [Finite H]
    [Group.IsSolvable H] [Group A] [Finite A] (hodd : Odd (Nat.card H)) (B : ℕ)
    (hB : ∀ (p : ℕ) (S : Subgroup A), p.Prime → p ≠ 2 → IsPGroup p S → Nat.card S ≤ B) :
    Nat.card (H →* A) ≤ Nat.card A * B ^ (Nat.card H).primeFactorsList.length := by
  obtain ⟨I, hI, ψ, hcard, hcover⟩ := exists_solvable_odd_hom_representatives H A hodd B hB
  let : Finite I := hI
  let decode (a : A × I) : H →* A := (MulAut.conj a.1⁻¹).toMonoidHom.comp (ψ a.2)
  have hdecode : Function.Surjective decode := by
    intro φ
    obtain ⟨i, a, ha⟩ := hcover φ
    refine ⟨(a, i), ?_⟩
    ext x
    have hx := DFunLike.congr_fun ha x
    change a * φ x * a⁻¹ = ψ i x at hx
    change a⁻¹ * ψ i x * (a⁻¹)⁻¹ = φ x
    rw [← hx]
    simp [mul_assoc]
  calc
    _ ≤ Nat.card (A × I) := Nat.card_le_card_of_surjective decode hdecode
    _ ≤ _ := by
      rw [Nat.card_prod]
      apply Nat.mul_le_mul_left
      exact hcard

private theorem card_hom_from_odd_sylow_le {Q A : Type} [Group Q] [Finite Q]
    [Group A] [Finite A] {p : ℕ} [Fact p.Prime] (P : Sylow p Q) (hp2 : p ≠ 2) (B : ℕ)
    (hB : ∀ (l : ℕ) (S : Subgroup A), l.Prime → l ≠ 2 → IsPGroup l S → Nat.card S ≤ B) :
    Nat.card (P →* A) ≤ Nat.card A * B ^ (Nat.card Q).factorization p := by
  have hp : p.Prime := Fact.out
  let : Group.IsNilpotent P := P.isPGroup'.isNilpotent
  have hc : Nat.card P = p ^ (Nat.card Q).factorization p := P.card_eq_multiplicity
  have hodd : Odd (Nat.card P) := by
    rw [hc]
    exact (hp.odd_of_ne_two hp2).pow
  simpa only [hc, hp.primeFactorsList_pow, List.length_replicate] using
    (card_hom_from_solvable_odd_le (A := A) hodd B hB)

private theorem oddPart_factorization_sum (n : ℕ) :
    (∑ p ∈ n.primeFactors.erase 2, n.factorization p) =
      (oddPart n).primeFactorsList.length := by
  have hf : (oddPart n).factorization = n.factorization.erase 2 :=
    Nat.factorization_ordCompl n 2
  have hs : (oddPart n).primeFactors = n.primeFactors.erase 2 := by
    change (oddPart n).factorization.support = _
    rw [hf, Finsupp.support_erase, Nat.support_factorization]
  rw [← hs]
  calc
    _ = ∑ p ∈ (oddPart n).primeFactors, (oddPart n).factorization p := by
      refine sum_congr rfl ?_
      intro p hp
      rw [hf, Finsupp.erase_ne (ne_of_mem_erase (hs ▸ hp))]
    _ = _ := by
      simp only [← Nat.primeFactorsList_count_eq]
      simpa only [List.toFinset_coe, Multiset.coe_count, Multiset.coe_card, Nat.toFinset_factors] using
        Multiset.toFinset_sum_count_eq ((oddPart n).primeFactorsList : Multiset ℕ)

/-- Fixing the action on a Sylow two subgroup leaves at most one odd Sylow
representative and one conjugating element per distinct odd prime. -/
theorem card_hom_with_fixed_sylow_two_le
    {Q A : Type} [Group Q] [Finite Q] [Group A] [Finite A] [Fact (Nat.Prime 2)]
    (P : Sylow 2 Q) (ρ : P →* A) (B : ℕ)
    (hB : ∀ (p : ℕ) (S : Subgroup A), p.Prime → p ≠ 2 → IsPGroup p S → Nat.card S ≤ B) :
    Nat.card {φ : Q →* A // φ.comp P.toSubgroup.subtype = ρ} ≤
      Nat.card A ^ (oddPart (Nat.card Q)).primeFactors.card *
        B ^ (oddPart (Nat.card Q)).primeFactorsList.length := by
  classical
  let I := (Nat.card Q).primeFactors
  let s := I.erase 2
  let R (i : I) : Sylow i Q :=
    if h : (i : ℕ) = 2 then h.symm ▸ P
    else
      let : Fact (Nat.Prime (i : ℕ)) := ⟨Nat.prime_of_mem_primeFactors i.property⟩
      default
  let j (p : s) : I := ⟨p, mem_of_mem_erase p.property⟩
  let X := {φ : Q →* A // φ.comp P.toSubgroup.subtype = ρ}
  let f (φ : X) (p : s) : R (j p) →* A := φ.val.comp (R (j p)).toSubgroup.subtype
  have hf : Function.Injective f := by
    intro φ ψ he
    apply Subtype.ext
    apply MonoidHom.eq_of_eqOn_dense (show Subgroup.closure (Set.univ : Set Q) = ⊤ from
      Subgroup.closure_univ)
    intro x _
    have hl : (⨆ i, (R i : Subgroup Q)) ≤ φ.1.eqLocus ψ.1 := by
      refine iSup_le fun i y hy => ?_
      change φ.1 y = ψ.1 y
      by_cases hi : (i : ℕ) = 2
      · rcases i with ⟨i, hi'⟩
        change i = 2 at hi
        subst i
        have hy' : y ∈ (P : Subgroup Q) := by simpa [R] using hy
        let u : P := ⟨y, hy'⟩
        exact (DFunLike.congr_fun φ.property u).trans (DFunLike.congr_fun ψ.property u).symm
      · let p : s := ⟨i, mem_erase.mpr ⟨hi, i.property⟩⟩
        let u : R (j p) := ⟨y, hy⟩
        exact DFunLike.congr_fun (congrFun he p) u
    exact hl (iSup_sylow_family_eq_top R ▸ Subgroup.mem_top x)
  have hcard (p : s) : Nat.card (R (j p) →* A) ≤ Nat.card A * B ^ (Nat.card Q).factorization p := by
    let : Fact (Nat.Prime (p : ℕ)) := ⟨Nat.prime_of_mem_primeFactors (j p).property⟩
    exact card_hom_from_odd_sylow_le (R (j p)) (ne_of_mem_erase p.property) B hB
  let : ∀ p : s, Finite (R (j p) →* A) :=
    fun p => Finite.of_injective (fun φ : R (j p) →* A => (φ : R (j p) → A)) DFunLike.coe_injective
  have hs : (oddPart (Nat.card Q)).primeFactors = s := by
    change (oddPart (Nat.card Q)).factorization.support = _
    rw [show (oddPart (Nat.card Q)).factorization = (Nat.card Q).factorization.erase 2 from
      Nat.factorization_ordCompl _ _, Finsupp.support_erase, Nat.support_factorization]
  calc
    _ ≤ Nat.card (∀ p : s, R (j p) →* A) := Nat.card_le_card_of_injective f hf
    _ = ∏ p : s, Nat.card (R (j p) →* A) := Nat.card_pi
    _ ≤ ∏ p : s, Nat.card A * B ^ (Nat.card Q).factorization p :=
      prod_le_prod fun p _ => hcard p
    _ = ∏ p ∈ s, Nat.card A * B ^ (Nat.card Q).factorization p :=
      prod_coe_sort s (fun p : ℕ => Nat.card A * B ^ (Nat.card Q).factorization p)
    _ = _ := by
      rw [prod_mul_distrib, prod_const, prod_pow_eq_pow_sum, oddPart_factorization_sum, hs]

/-- When a solvable odd subgroup and a Sylow two subgroup generate the group,
fixing the binary restriction leaves one odd action representative and one conjugator. -/
theorem card_hom_with_fixed_sylow_two_le_of_solvable_odd_subgroup
    {Q A : Type} [Group Q] [Finite Q] [Group A] [Finite A] [Fact (Nat.Prime 2)]
    (P : Sylow 2 Q) (H : Subgroup Q) [Group.IsSolvable H]
    (hgen : H ⊔ (P : Subgroup Q) = ⊤) (hodd : Odd (Nat.card H))
    (ρ : P →* A) (B : ℕ)
    (hB : ∀ (p : ℕ) (S : Subgroup A), p.Prime → p ≠ 2 → IsPGroup p S → Nat.card S ≤ B) :
    Nat.card {φ : Q →* A // φ.comp P.toSubgroup.subtype = ρ} ≤
      Nat.card A * B ^ (Nat.card H).primeFactorsList.length := by
  let X := {φ : Q →* A // φ.comp P.toSubgroup.subtype = ρ}
  let f (φ : X) : H →* A := φ.val.comp H.subtype
  have hf : Function.Injective f := by
    intro φ ψ he
    apply Subtype.ext
    have hP : φ.val.comp P.toSubgroup.subtype = ψ.val.comp P.toSubgroup.subtype :=
      φ.property.trans ψ.property.symm
    have hle : H ⊔ (P : Subgroup Q) ≤ φ.val.eqLocus ψ.val :=
      sup_le (fun x hx => DFunLike.congr_fun he (⟨x, hx⟩ : H))
        (fun x hx => DFunLike.congr_fun hP (⟨x, hx⟩ : P))
    ext x
    exact hle (hgen ▸ Subgroup.mem_top x)
  let : Finite (H →* A) :=
    Finite.of_injective (fun φ : H →* A => (φ : H → A)) DFunLike.coe_injective
  exact (Nat.card_le_card_of_injective f hf).trans (card_hom_from_solvable_odd_le hodd B hB)

end Erdos1160

/-- info: 'Erdos1160.card_hom_with_fixed_sylow_two_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_hom_with_fixed_sylow_two_le

/-- info: 'Erdos1160.card_hom_with_fixed_sylow_two_le_of_solvable_odd_subgroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_hom_with_fixed_sylow_two_le_of_solvable_odd_subgroup
