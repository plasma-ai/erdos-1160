module

public import Erdos1160.Definitions
public import Mathlib.Data.Nat.Factors

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.SetTheory.Cardinal.NatCard
meta import Lean.Elab.Tactic.Omega

/-!
# The exponent left after choosing simple socle factors
-/

@[expose] public section

open CategoryTheory Finset

namespace Erdos1160

/-- A nonabelian finite group has at least two prime factors in its order,
counting multiplicity. -/
theorem two_le_primeFactorsList_length_of_nonabelian (H : Type*) [Group H] [Finite H]
    (hH : ¬ IsMulCommutative H) : 2 ≤ (Nat.card H).primeFactorsList.length := by
  have hn : 1 < Nat.card H := by
    rcases subsingleton_or_nontrivial H with h | h
    · exact (hH ⟨⟨fun a b => h.elim (a * b) (b * a)⟩⟩).elim
    · exact Finite.one_lt_card_iff_nontrivial.mpr h
  have hpos := ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr hn
  change 0 < (Nat.card H).primeFactorsList.length at hpos
  by_contra h
  have hp : (Nat.card H).Prime := ArithmeticFunction.cardFactors_eq_one_iff_prime.mp (by
    change (Nat.card H).primeFactorsList.length = 1
    omega)
  let : Fact (Nat.card H).Prime := ⟨hp⟩
  let : IsCyclic H := isCyclic_of_prime_card (p := Nat.card H) rfl
  exact hH inferInstance

/-- Prime multiplicities add across a finite product of positive orders. -/
theorem primeFactorsList_length_prod_of_pos {k : ℕ} (s : Fin k → ℕ)
    (hpos : ∀ i, 0 < s i) :
    (∏ i, s i).primeFactorsList.length = ∑ i, (s i).primeFactorsList.length := by
  classical
  have hprod (A : Finset (Fin k)) :
      (∏ i ∈ A, s i).primeFactorsList.length = ∑ i ∈ A, (s i).primeFactorsList.length := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert a A ha ih =>
        rw [prod_insert ha, sum_insert ha]
        have hA : 0 < ∏ i ∈ A, s i := Finset.prod_pos fun i _ => hpos i
        have hmul := (Nat.perm_primeFactorsList_mul (hpos a).ne' hA.ne').length_eq
        simpa only [List.length_append, ih] using hmul
  exact hprod univ

/-- The prime multiplicity of the ambient order is the sum for the
component orders and the multiplicity of their complementary divisor. -/
theorem primeFactorsList_length_eq_sum_add_quotient_of_prod_dvd {n k : ℕ}
    (hn : 0 < n) (s : Fin k → ℕ) (hpos : ∀ i, 0 < s i) (hd : (∏ i, s i) ∣ n) :
    n.primeFactorsList.length =
      (∑ i, (s i).primeFactorsList.length) + (n / ∏ i, s i).primeFactorsList.length := by
  classical
  let D := ∏ i, s i
  let l := n / D
  have hD : 0 < D := Nat.pos_of_dvd_of_pos hd hn
  have hDl : D * l = n := Nat.mul_div_cancel' hd
  have hl : 0 < l := Nat.pos_of_ne_zero fun h => by
    rw [h, Nat.mul_zero] at hDl
    exact hn.ne' hDl.symm
  have hmul := (Nat.perm_primeFactorsList_mul hD.ne' hl.ne').length_eq
  rw [hDl, List.length_append] at hmul
  exact hmul.trans (congrArg (· + l.primeFactorsList.length)
    (primeFactorsList_length_prod_of_pos s hpos))

/-- Simple type choices and the fixed-product outer subgroup count leave
two powers of the ambient order available for every component. -/
theorem product_socle_bound_le_of_simple_census {n k : ℕ}
    (A : FiniteGrp.{0} → Prop) (s : Fin k → ℕ) (hn : 0 < n)
    (hpos : ∀ i, 0 < s i) (hd : (∏ i, s i) ∣ n)
    (hfactor : ∀ i, 2 ≤ (s i).primeFactorsList.length)
    (hcensus : ∀ d, gWith A d ≤ d ^ (2 * d.primeFactorsList.length - 4)) :
    (∏ i, gWith A (s i)) * n ^ (2 * (n / ∏ i, s i).primeFactorsList.length + 2 * k) ≤
      n ^ (2 * n.primeFactorsList.length - 2 * k) := by
  classical
  let b (i : Fin k) := (s i).primeFactorsList.length
  let c (i : Fin k) := 2 * b i - 4
  let t := (n / ∏ i, s i).primeFactorsList.length
  have hr : n.primeFactorsList.length = (∑ i, b i) + t :=
    primeFactorsList_length_eq_sum_add_quotient_of_prod_dvd hn s hpos hd
  have hc : (∑ i, c i) + 4 * k = 2 * ∑ i, b i := by
    calc
      _ = ∑ i, (c i + 4) := by simp [sum_add_distrib, Nat.mul_comm]
      _ = ∑ i, 2 * b i := by
        apply sum_congr rfl
        intro i _
        have hi : 2 ≤ b i := hfactor i
        change (2 * b i - 4) + 4 = 2 * b i
        omega
      _ = _ := by rw [Finset.mul_sum]
  have htypes : (∏ i, gWith A (s i)) ≤ n ^ (∑ i, c i) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    apply prod_le_prod
    intro i _
    have hle : s i ≤ n := Nat.le_of_dvd hn ((dvd_prod_of_mem s (mem_univ i)).trans hd)
    exact (hcensus (s i)).trans (Nat.pow_le_pow_left hle (c i))
  calc
    _ ≤ n ^ (∑ i, c i) * n ^ (2 * t + 2 * k) := Nat.mul_le_mul_right _ htypes
    _ = n ^ ((∑ i, c i) + (2 * t + 2 * k)) := (pow_add _ _ _).symm
    _ = _ := congrArg (n ^ ·) (by omega)

end Erdos1160

/-- info: 'Erdos1160.two_le_primeFactorsList_length_of_nonabelian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.two_le_primeFactorsList_length_of_nonabelian

/-- info: 'Erdos1160.product_socle_bound_le_of_simple_census' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.product_socle_bound_le_of_simple_census
