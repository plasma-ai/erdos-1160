/-
Left to Solve (https://lefttosolve.com)
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
SPDX-License-Identifier: Apache-2.0
Source revision with the Apache-2.0 license and NOTICE:
https://github.com/lefttosolve2/open-math-agents/tree/bdd399ae9a0f63504cc1d82c6154ea4a1460efb3
-/
module

public import Erdos1160.InjectivelyMarkedGroup
public import Mathlib.GroupTheory.Sylow

/-!
# Counting by prescribed Sylow profiles

The profile projection argument adapts the Apache-2.0 proof in the public
Erdős 1160 work of Dolcruz, with chief-series counting by nathanrblum-lab
and a representation bound adapted from wispiANt
(https://github.com/lefttosolve2/open-math-agents/pull/39561).
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory
open scoped BigOperators

namespace Erdos1160

/-- The list of Sylow isomorphism classes at the primes dividing the order. -/
abbrev SylowProfile (n : ℕ) :=
  ∀ p : n.primeFactors, classesWith (fun _ => True) ((p : ℕ) ^ n.factorization p)

/-- A chosen abstract group in a Sylow class. -/
noncomputable def sylowProfileRepresentative {a : ℕ}
    (x : classesWith (fun _ => True) a) : FiniteGrp.{0} :=
  x.property.choose

theorem sylowProfileRepresentative_cls {a : ℕ}
    (x : classesWith (fun _ => True) a) : cls (sylowProfileRepresentative x) = x.val :=
  x.property.choose_spec.2

theorem sylowProfileRepresentative_card {a : ℕ}
    (x : classesWith (fun _ => True) a) : Nat.card (sylowProfileRepresentative x) = a :=
  x.property.choose_spec.1.1

theorem card_sylowProfile (n : ℕ) :
    Nat.card (SylowProfile n) = ∏ p ∈ n.primeFactors, g (p ^ n.factorization p) := by
  rw [Nat.card_pi]
  have hcard (k : ℕ) : Nat.card ↥(classesWith (fun _ => True) k) = g k := by
    rw [Nat.card_coe_set_eq, g]
    simp only [classesWith, and_true]
  simp_rw [hcard]
  exact Finset.prod_finset_coe (fun p => g (p ^ n.factorization p)) n.primeFactors

/-- Each group class admits a marked representative over a Sylow profile. -/
theorem classesWith_subset_range_marked_profiles (A : FiniteGrp.{0} → Prop) (n : ℕ) :
    classesWith A n ⊆
      Set.range (fun z : Σ p : SylowProfile n, InjectivelyMarkedGroupClass A n
        (fun i => (sylowProfileRepresentative (p i) : Type)) => z.2.forget) := by
  classical
  rintro _ ⟨G, ⟨rfl, hG⟩, rfl⟩
  let S (p : (Nat.card G).primeFactors) : Sylow (p : ℕ) G := by
    let : Fact (p : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
    exact default
  let profile : SylowProfile (Nat.card G) := fun p => by
    let : Fact (p : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
    exact ⟨cls (FiniteGrp.of (S p)), FiniteGrp.of (S p), ⟨(S p).card_eq_multiplicity, trivial⟩, rfl⟩
  let e (p : (Nat.card G).primeFactors) : (sylowProfileRepresentative (profile p) : Type) ≃* (S p) :=
    ((cls_eq_iff _ (FiniteGrp.of (S p))).mp (sylowProfileRepresentative_cls (profile p))).some
  let M : InjectivelyMarkedGroup A (Nat.card G)
      (fun p => (sylowProfileRepresentative (profile p) : Type)) :=
    { group := G
      card_eq := rfl
      property := hG
      mark := fun p => (S p).toSubgroup.subtype.comp (e p).toMonoidHom
      mark_injective := fun p => Subtype.val_injective.comp (e p).injective }
  exact ⟨⟨profile, Quotient.mk _ M⟩, rfl⟩

/-- A uniform marked count multiplies the number of possible Sylow profiles. -/
theorem gWith_le_mul_sylow_profiles_of_marked (A : FiniteGrp.{0} → Prop) (n B : ℕ)
    (h : ∀ p : SylowProfile n,
      Finite (InjectivelyMarkedGroupClass A n (fun i => (sylowProfileRepresentative (p i) : Type))) ∧
      Nat.card (InjectivelyMarkedGroupClass A n
        (fun i => (sylowProfileRepresentative (p i) : Type))) ≤ B) :
    gWith A n ≤ B * ∏ p ∈ n.primeFactors, g (p ^ n.factorization p) := by
  classical
  let (p : n.primeFactors) : Finite (classesWith (fun _ => True) ((p : ℕ) ^ n.factorization p)) :=
    classesWith_finite _ _
  let : Finite (SylowProfile n) :=
    inferInstanceAs (Finite (∀ p : n.primeFactors, classesWith _ _))
  let : Fintype (SylowProfile n) := Fintype.ofFinite _
  let M (p : SylowProfile n) :=
    InjectivelyMarkedGroupClass A n (fun i => (sylowProfileRepresentative (p i) : Type))
  let (p : SylowProfile n) : Finite (M p) := (h p).1
  let realize (z : Σ p : SylowProfile n, M p) := z.2.forget
  calc
    gWith A n ≤ (Set.range realize).ncard :=
      Set.ncard_le_ncard (classesWith_subset_range_marked_profiles A n) (Set.finite_range _)
    _ ≤ Nat.card (Σ p : SylowProfile n, M p) :=
      Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ = ∑ p : SylowProfile n, Nat.card (M p) := Nat.card_sigma
    _ ≤ ∑ _ : SylowProfile n, B := Finset.sum_le_sum (fun p _ => (h p).2)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm B, ← Nat.card_eq_fintype_card,
        card_sylowProfile]
      rfl

end Erdos1160

/-- info: 'Erdos1160.gWith_le_mul_sylow_profiles_of_marked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_le_mul_sylow_profiles_of_marked
