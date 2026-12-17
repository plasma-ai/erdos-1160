module

public import Erdos1160.BinaryCoreRadicalReduction
public import Erdos1160.PiSimpleOuterAutomorphismOrder
public import Erdos1160.RadicalFreeProductSocleProfile

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The binary part of a group with a product of simple socle factors
-/

@[expose] public section

open Finset

namespace Erdos1160

private theorem ordProj_two_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    ordProj[2] (∏ i ∈ s, f i) = ∏ i ∈ s, ordProj[2] (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      have hfi : f i ≠ 0 := hf i (mem_insert_self _ _)
      have hfs (j) (hj : j ∈ s) : f j ≠ 0 := hf j (mem_insert_of_mem hj)
      have hprod : (∏ j ∈ s, f j) ≠ 0 :=
        (prod_pos fun j hj => Nat.pos_of_ne_zero (hfs j hj)).ne'
      rw [prod_insert hi, prod_insert hi, Nat.ordProj_mul 2 hfi hprod, ih hfs]

private theorem oddPart_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    oddPart (∏ i ∈ s, f i) = ∏ i ∈ s, oddPart (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [oddPart]
  | @insert i s hi ih =>
      have hmul (a b : ℕ) : oddPart (a * b) = oddPart a * oddPart b :=
        Nat.ordCompl_mul a b 2
      rw [prod_insert hi, prod_insert hi, hmul, ih]

/-- The two-primary part of the ambient group is controlled by the
two-primary parts of its simple socle factors and their outer automorphism
groups. The permutations of the factors cost at most one factor of two per
factor. -/
theorem binaryPartAtMostOddSquare_of_fixed_product_socle
    {ι : Type} [Fintype ι] [DecidableEq ι] (S : ι → Type)
    [∀ i, Group (S i)] [∀ i, Finite (S i)] [∀ i, IsSimpleGroup (S i)]
    (hNonabelian : ∀ i, ¬ IsMulCommutative (S i))
    (hFactor : ∀ i, 2 * ordProj[2] (Nat.card (S i)) *
      ordProj[2] (Nat.card (OuterAutomorphismGroup (S i))) ≤ oddPart (Nat.card (S i)) ^ 2)
    (G : FiniteGrp.{0}) (hG : HasRadicalFreeSocleType (∀ i, S i) G) :
    BinaryPartAtMostOddSquare (Nat.card G) := by
  classical
  let T := ∀ i, S i
  let d := Nat.card T
  let b := ∏ i, Nat.card (OuterAutomorphismGroup (S i))
  let k := Nat.card ι
  obtain ⟨hrad, ⟨e⟩⟩ := hG
  obtain ⟨U, _, ⟨eU⟩⟩ := exists_outer_subgroup_model_of_socle hrad e
  have hcard : Nat.card G = d * Nat.card U := by
    rw [(socle G).card_eq_card_quotient_mul_card_subgroup, Nat.card_congr eU.toEquiv,
      Nat.card_congr e.toEquiv, mul_comm]
  have hbpos : 0 < b := prod_pos fun _ _ => Nat.card_pos
  have hord : ordProj[2] (Nat.card U) ≤ ordProj[2] (b * k.factorial) := by
    have hdiv := U.card_subgroup_dvd_card.trans (card_outer_pi_dvd_prod_mul_factorial S hNonabelian)
    exact Nat.le_of_dvd (Nat.two_pow_pos _)
      (Nat.ordProj_dvd_ordProj_of_dvd (mul_ne_zero hbpos.ne' (Nat.factorial_ne_zero k)) hdiv 2)
  have hfac :
      ordProj[2] (Nat.card U) ≤ (∏ i, ordProj[2] (Nat.card (OuterAutomorphismGroup (S i)))) * 2 ^ k := by
    refine hord.trans ?_
    rw [Nat.ordProj_mul 2 hbpos.ne' (Nat.factorial_ne_zero k)]
    dsimp [b]
    rw [ordProj_two_finset_prod _ _ (fun _ _ => Nat.card_pos.ne')]
    exact Nat.mul_le_mul_left _ (pow_factorial_factorization_le_two_pow Nat.prime_two k)
  have hdbin : ordProj[2] d = ∏ i, ordProj[2] (Nat.card (S i)) := by
    dsimp [d, T]
    rw [Nat.card_pi, ordProj_two_finset_prod _ _ (fun _ _ => Nat.card_pos.ne')]
  have hdodd : oddPart d = ∏ i, oddPart (Nat.card (S i)) := by
    dsimp [d, T]
    rw [Nat.card_pi, oddPart_finset_prod]
  have hodddvd : oddPart d ∣ oddPart (Nat.card G) := by
    refine ⟨oddPart (Nat.card U), ?_⟩
    rw [hcard]
    exact Nat.ordCompl_mul d (Nat.card U) 2
  have hoddle : oddPart d ≤ oddPart (Nat.card G) :=
    Nat.le_of_dvd (odd_oddPart Nat.card_pos.ne').pos hodddvd
  change ordProj[2] (Nat.card G) ≤ oddPart (Nat.card G) ^ 2
  calc
    _ = ordProj[2] d * ordProj[2] (Nat.card U) := by
      rw [hcard, Nat.ordProj_mul 2 Nat.card_pos.ne' Nat.card_pos.ne']
    _ ≤ ordProj[2] d * ((∏ i, ordProj[2] (Nat.card (OuterAutomorphismGroup (S i)))) * 2 ^ k) :=
      Nat.mul_le_mul_left _ hfac
    _ = ∏ i, 2 * ordProj[2] (Nat.card (S i)) * ordProj[2] (Nat.card (OuterAutomorphismGroup (S i))) := by
      rw [hdbin, show 2 ^ k = ∏ _ : ι, (2 : ℕ) by simp [k]]
      rw [prod_mul_distrib, prod_mul_distrib]
      ac_rfl
    _ ≤ ∏ i, oddPart (Nat.card (S i)) ^ 2 := prod_le_prod fun i _ => hFactor i
    _ = oddPart d ^ 2 := by rw [hdodd, prod_pow]
    _ ≤ _ := Nat.pow_le_pow_left hoddle 2

/-- The factorwise binary bound for simple groups suffices for every
finite group with trivial solvable radical. -/
theorem binaryPartAtMostOddSquare_of_simple_component_bounds
    (hFactor : ∀ H : FiniteGrp.{0}, IsSimpleGroup H → ¬ IsMulCommutative H →
      2 * ordProj[2] (Nat.card H) * ordProj[2] (Nat.card (OuterAutomorphismGroup H)) ≤ oddPart (Nat.card H) ^ 2)
    (G : FiniteGrp.{0}) (hrad : ∀ H : Subgroup G, H.Normal → Group.IsSolvable H → H = ⊥) :
    BinaryPartAtMostOddSquare (Nat.card G) := by
  classical
  obtain ⟨k, s, _, _, _, _, F, hF, hprofile⟩ := exists_nonabelian_simple_socle_profile G hrad
  let S (i : Fin k) : Type := F i
  let : ∀ i, IsSimpleGroup (S i) := fun i => (hF i).2.1
  exact binaryPartAtMostOddSquare_of_fixed_product_socle S
    (fun i => (hF i).2.2) (fun i => hFactor (F i) (hF i).2.1 (hF i).2.2) G hprofile

end Erdos1160

/-- info: 'Erdos1160.binaryPartAtMostOddSquare_of_fixed_product_socle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.binaryPartAtMostOddSquare_of_fixed_product_socle

/-- info: 'Erdos1160.binaryPartAtMostOddSquare_of_simple_component_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.binaryPartAtMostOddSquare_of_simple_component_bounds
