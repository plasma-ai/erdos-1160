module

public import Erdos1160.SylowActionCount

import all Erdos1160.PrimeSquareAutRank
import Mathlib.Data.SetLike.Fintype

/-!
# Counting subgroups of a specified order using Sylow generators
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace Erdos1160

/-- One ambient Sylow subgroup and a tuple in it record each prime
component of a subgroup of order `l`. -/
theorem card_subgroups_of_order_le_sylow_product (X : Type*) [Group X] [Finite X] (l : ℕ) :
    Nat.card {U : Subgroup X // Nat.card U = l} ≤
      ∏ p ∈ l.primeFactors, Nat.card (Sylow p X) * (p ^ (Nat.card X).factorization p) ^ l.factorization p := by
  classical
  let I := l.primeFactors
  let Code := ∀ p : I, Σ S : Sylow (p : ℕ) X, Fin (l.factorization p) → S
  let decode (c : Code) : Subgroup X :=
    ⨆ p : I, Subgroup.closure (Set.range fun i => ((c p).2 i : X))
  have hcover (U : {U : Subgroup X // Nat.card U = l}) : ∃ c : Code, decode c = U.val := by
    obtain ⟨U, hU⟩ := U
    subst l
    let P (p : I) : Sylow (p : ℕ) U := default
    have hgen (p : I) : ∃ (S : Sylow (p : ℕ) X) (t : Fin ((Nat.card U).factorization p) → S),
        Subgroup.closure (Set.range fun i => (t i : X)) = (P p).toSubgroup.map U.subtype := by
      have hp : (p : ℕ).Prime := Nat.prime_of_mem_primeFactors p.property
      let : Fact (Nat.Prime (p : ℕ)) := ⟨hp⟩
      obtain ⟨S, hS⟩ := ((P p).isPGroup'.map U.subtype).exists_le_sylow
      have hr : Group.rank (P p) ≤ (Nat.card U).factorization p :=
        rank_le_of_card_prime_pow (P p) hp (P p).card_eq_multiplicity
      obtain ⟨q, hq⟩ := exists_generating_tuple_of_rank_le hr
      let t (i : Fin ((Nat.card U).factorization p)) : S :=
        ⟨((q i : U) : X), hS ⟨(q i : U), (q i).property, rfl⟩⟩
      refine ⟨S, t, ?_⟩
      change Subgroup.closure (Set.range (U.subtype ∘ (P p).toSubgroup.subtype ∘ q)) =
        (P p).toSubgroup.map U.subtype
      rw [Set.range_comp, Set.range_comp, ← MonoidHom.map_closure, ← MonoidHom.map_closure,
        hq, Subgroup.map_top, Subgroup.range_subtype]
    choose S t ht using hgen
    let c : Code := fun p => ⟨S p, t p⟩
    refine ⟨c, ?_⟩
    have hmap := congrArg (fun K : Subgroup U => K.map U.subtype) (iSup_sylow_family_eq_top P)
    rw [Subgroup.map_iSup, Subgroup.map_top, Subgroup.range_subtype] at hmap
    calc
      decode c = ⨆ p : I, (P p).toSubgroup.map U.subtype :=
        congrArg (fun K : I → Subgroup X => ⨆ p, K p) (funext ht)
      _ = U := hmap
  choose c hc using hcover
  have hinj : Function.Injective c := by
    intro U V h
    exact Subtype.ext ((hc U).symm.trans ((congrArg decode h).trans (hc V)))
  have hcard (p : I) :
      Nat.card (Σ S : Sylow (p : ℕ) X, Fin (l.factorization p) → S) =
        Nat.card (Sylow (p : ℕ) X) * ((p : ℕ) ^ (Nat.card X).factorization p) ^ l.factorization p := by
    let : Fact (Nat.Prime (p : ℕ)) := ⟨Nat.prime_of_mem_primeFactors p.property⟩
    let : Fintype (Sylow (p : ℕ) X) := Fintype.ofFinite _
    have hS (S : Sylow (p : ℕ) X) : Nat.card (Fin (l.factorization p) → S) =
        ((p : ℕ) ^ (Nat.card X).factorization p) ^ l.factorization p := by
      rw [Nat.card_fun, Nat.card_fin]
      exact congrArg (fun n : ℕ => n ^ l.factorization p) S.card_eq_multiplicity
    rw [Nat.card_sigma, Finset.sum_const_nat (fun S _ => hS S), Finset.card_univ,
      ← Nat.card_eq_fintype_card]
  calc
    _ ≤ Nat.card Code := Nat.card_le_card_of_injective c hinj
    _ = ∏ p : I, Nat.card (Sylow (p : ℕ) X) * ((p : ℕ) ^ (Nat.card X).factorization p) ^ l.factorization p := by
      rw [Nat.card_pi]
      exact Finset.prod_congr rfl fun p _ => hcard p
    _ = _ := Finset.prod_coe_sort l.primeFactors
      (fun p : ℕ => Nat.card (Sylow p X) * (p ^ (Nat.card X).factorization p) ^ l.factorization p)

private theorem sum_factorization_eq_primeFactorsList_length (l : ℕ) :
    (∑ p ∈ l.primeFactors, l.factorization p) = l.primeFactorsList.length := by
  simpa only [Nat.toFinset_factors, Nat.primeFactorsList_count_eq] using
    (List.sum_toFinset_count_eq_length l.primeFactorsList)

/-- Uniform Sylow multiplicity and size bounds give a factor for each
distinct prime and a factor for each prime with multiplicity. -/
theorem card_subgroups_of_order_le_sylow_bounds (X : Type*) [Group X] [Finite X] (l M B : ℕ)
    (hM : ∀ p ∈ l.primeFactors, Nat.card (Sylow p X) ≤ M)
    (hB : ∀ p ∈ l.primeFactors, ∀ S : Sylow p X, Nat.card S ≤ B) :
    Nat.card {U : Subgroup X // Nat.card U = l} ≤ M ^ l.primeFactors.card * B ^ l.primeFactorsList.length := by
  calc
    _ ≤ _ := card_subgroups_of_order_le_sylow_product X l
    _ ≤ ∏ p ∈ l.primeFactors, M * B ^ l.factorization p := by
      refine Finset.prod_le_prod fun p hp => Nat.mul_le_mul (hM p hp) ?_
      let : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
      let S : Sylow p X := default
      have h := hB p hp S
      rw [S.card_eq_multiplicity] at h
      exact Nat.pow_le_pow_left h _
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum,
        sum_factorization_eq_primeFactorsList_length]

private theorem one_le_factorization_of_mem_primeFactors {l p : ℕ} (hp : p ∈ l.primeFactors) :
    1 ≤ l.factorization p := by
  obtain ⟨hp, hd, hl⟩ := Nat.mem_primeFactors.mp hp
  exact hp.factorization_pos_of_dvd hl hd

/-- The ambient Sylow count times one Sylow order is at most the ambient
group order. This pays for one generator value per prime. -/
theorem card_subgroups_of_order_le_sylow_product_shortened (X : Type*) [Group X] [Finite X] (l : ℕ) :
    Nat.card {U : Subgroup X // Nat.card U = l} ≤
      ∏ p ∈ l.primeFactors, Nat.card X * (p ^ (Nat.card X).factorization p) ^ (l.factorization p - 1) := by
  calc
    _ ≤ _ := card_subgroups_of_order_le_sylow_product X l
    _ ≤ _ := by
      refine Finset.prod_le_prod fun p hp => ?_
      let : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
      let S : Sylow p X := default
      have hdiv := mul_dvd_mul_right S.card_dvd_index (Nat.card S)
      rw [show S.index * Nat.card S = Nat.card X from S.toSubgroup.index_mul_card] at hdiv
      have hcard := Nat.le_of_dvd (Nat.card_pos (α := X)) hdiv
      rw [S.card_eq_multiplicity] at hcard
      calc
        _ = (Nat.card (Sylow p X) * p ^ (Nat.card X).factorization p) *
              (p ^ (Nat.card X).factorization p) ^ (l.factorization p - 1) := by
          rw [Nat.mul_assoc, ← pow_succ', Nat.sub_add_cancel (one_le_factorization_of_mem_primeFactors hp)]
        _ ≤ _ := Nat.mul_le_mul_right _ hcard

/-- A uniform bound on the Sylow orders can be applied after paying for
one tuple entry per distinct prime with the ambient group order. -/
theorem card_subgroups_of_order_le_sylow_bounds_shortened (X : Type*) [Group X] [Finite X] (l B : ℕ)
    (hB : ∀ p ∈ l.primeFactors, ∀ S : Sylow p X, Nat.card S ≤ B) :
    Nat.card {U : Subgroup X // Nat.card U = l} ≤
      Nat.card X ^ l.primeFactors.card * B ^ (l.primeFactorsList.length - l.primeFactors.card) := by
  calc
    _ ≤ _ := card_subgroups_of_order_le_sylow_product_shortened X l
    _ ≤ ∏ p ∈ l.primeFactors, Nat.card X * B ^ (l.factorization p - 1) := by
      refine Finset.prod_le_prod fun p hp => Nat.mul_le_mul_left _ ?_
      let : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
      let S : Sylow p X := default
      have h := hB p hp S
      rw [S.card_eq_multiplicity] at h
      exact Nat.pow_le_pow_left h _
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum,
        Finset.sum_tsub_distrib _ (fun _ hp => one_le_factorization_of_mem_primeFactors hp),
        sum_factorization_eq_primeFactorsList_length, Finset.sum_const_nat (fun _ _ => rfl), Nat.mul_one]

end Erdos1160

/-- info: 'Erdos1160.card_subgroups_of_order_le_sylow_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_subgroups_of_order_le_sylow_product

/-- info: 'Erdos1160.card_subgroups_of_order_le_sylow_bounds_shortened' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_subgroups_of_order_le_sylow_bounds_shortened
