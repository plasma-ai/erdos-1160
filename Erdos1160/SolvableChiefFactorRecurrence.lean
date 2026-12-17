module

public import Erdos1160.ElementaryIrreducibleExtensionCount
public import Mathlib.Data.Nat.Factorization.PrimePow

import all Erdos1160.OddExtensionFibers
import Erdos1160.SolvableChiefFactor

/-!
# Counting groups by a minimal normal elementary abelian subgroup

Transport a chief factor and its quotient to explicit group representatives
before applying the irreducible extension count. Use one branch per
prime-power divisor.
-/

@[expose] public section

open CategoryTheory Finset

namespace Erdos1160

/-- A chief factor with the given coordinates and a quotient satisfying `A`. -/
def HasElementaryChiefFactorWithQuotient (A : FiniteGrp.{0} → Prop) (p r q : ℕ)
    (E : FiniteGrp.{0}) : Prop :=
  ∃ (N : Subgroup E) (_ : N.Normal), Nat.card (E ⧸ N) = q ∧ A (FiniteGrp.of (E ⧸ N)) ∧
    Nonempty (N ≃* ElementaryAbelianCoordinates p r) ∧
      ∀ M : Subgroup E, M.Normal → M ≤ N → M = ⊥ ∨ M = N

/-- An elementary abelian extension whose quotient action is irreducible. -/
abbrev HasIrreducibleElementaryExtension (p r : ℕ) [Fact p.Prime]
    (Q : Type) [Group Q] (E : FiniteGrp.{0}) : Prop :=
  ∃ S : GroupExtension (ElementaryAbelianCoordinates p r) E Q,
    (elementaryCoordinateRepresentation p r S.quotientAction).IsIrreducible

/-- Count the irreducible extensions of one representative of each allowed
quotient class for a fixed elementary abelian chief factor. -/
theorem gWith_elementary_chief_factor_with_quotient_le_of_bound (A : FiniteGrp.{0} → Prop)
    (p r q B : ℕ) [Fact p.Prime] (hr : 0 < r)
    (hB : ∀ Q : FiniteGrp.{0}, Nat.card Q = q → A Q →
      gWith (HasIrreducibleElementaryExtension p r Q) (p ^ r * q) ≤ B) :
    gWith (HasElementaryChiefFactorWithQuotient A p r q) (p ^ r * q) ≤ gWith A q * B := by
  classical
  let X := classesWith A q
  let : Fintype X := (classesWith_finite _ q).fintype
  let Q (x : X) : FiniteGrp.{0} := x.property.choose
  have hQ (x : X) : Nat.card (Q x) = q := x.property.choose_spec.1.1
  have hAQ (x : X) : A (Q x) := x.property.choose_spec.1.2
  have hcls (x : X) : cls (Q x) = x.val := x.property.choose_spec.2
  let P (x : X) := HasIrreducibleElementaryExtension p r (Q x)
  have hcover : gWith (HasElementaryChiefFactorWithQuotient A p r q) (p ^ r * q) ≤
      ∑ x : X, gWith (P x) (p ^ r * q) := by
    apply gWith_le_sum_of_cover
    rintro E _ ⟨N, hN, hq, hA, ⟨eN⟩, hmin⟩
    let : N.Normal := hN
    let Q₀ := FiniteGrp.of (E ⧸ N)
    let x : X := ⟨cls Q₀, Q₀, ⟨hq, hA⟩, rfl⟩
    obtain ⟨eQ⟩ := (cls_eq_iff Q₀ (Q x)).mp (hcls x).symm
    let S := changeKernel eN.symm (extensionOfQuotient N eQ)
    have hrange : S.inl.range = N := by
      change (N.subtype.comp eN.symm.toMonoidHom).range = N
      rw [MonoidHom.range_comp, MonoidHom.range_eq_top.mpr eN.symm.surjective,
        Subgroup.map_top, Subgroup.range_subtype]
    have hSmin (M : Subgroup E) (hM : M.Normal) (hMS : M ≤ S.inl.range) :
        M = ⊥ ∨ M = S.inl.range := by
      rw [hrange] at hMS ⊢
      exact hmin M hM hMS
    exact ⟨x, S, elementaryCoordinateRepresentation_irreducible_of_minimal_normal_kernel p r hr S hSmin⟩
  calc
    _ ≤ ∑ x : X, gWith (P x) (p ^ r * q) := hcover
    _ ≤ ∑ _x : X, B := sum_le_sum fun x _ => hB (Q x) (hQ x) (hAQ x)
    _ = _ := by
      change (∑ _x : X, B) = Nat.card X * B
      simp only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_eq_nat_card, Nat.cast_id]

/-- The general irreducible extension bound for each allowed quotient class. -/
theorem gWith_elementary_chief_factor_with_quotient_le (A : FiniteGrp.{0} → Prop)
    (p r q : ℕ) [Fact p.Prime] (hr : 0 < r) :
    gWith (HasElementaryChiefFactorWithQuotient A p r q) (p ^ r * q) ≤
      gWith A q * (q * p ^ (r * (q.factorization p + 1).choose 2)) := by
  apply gWith_elementary_chief_factor_with_quotient_le_of_bound A p r q _ hr
  intro Q hQ _
  have h := gWith_elementary_abelian_extension_le_of_irreducible_action p r Q
  rw [hQ] at h
  exact h

/-- Fixed-quotient bounds for each elementary abelian chief factor order
and each allowed quotient order. -/
def ElementaryChiefFactorQuotientBounds (A : FiniteGrp.{0} → Prop) (cost : ℕ → ℕ → ℕ) : Prop :=
  ∀ (p r q : ℕ) [Fact p.Prime], 0 < r → ∀ Q : FiniteGrp.{0},
    Nat.card Q = q → A Q →
      gWith (HasIrreducibleElementaryExtension p r Q) (p ^ r * q) ≤ cost (p ^ r) q

private def defaultChiefFactorCost (d q : ℕ) : ℕ :=
  q * d ^ (q.factorization d.minFac + 1).choose 2

private theorem defaultChiefFactorQuotientBounds (A : FiniteGrp.{0} → Prop) :
    ElementaryChiefFactorQuotientBounds A defaultChiefFactorCost := by
  intro p r q hp hr Q hQ _
  have h := gWith_elementary_abelian_extension_le_of_irreducible_action p r Q
  rw [hQ] at h
  simpa only [defaultChiefFactorCost, (Fact.out : p.Prime).pow_minFac hr.ne', pow_mul] using h

/-- A cover by elementary abelian chief factors yields a count over the
prime-power divisors and the allowed quotient classes. -/
theorem gWith_le_sum_elementary_chief_factors_of_fixed_bounds
    (P A : FiniteGrp.{0} → Prop) (cost : ℕ → ℕ → ℕ)
    (hcost : ElementaryChiefFactorQuotientBounds A cost) (n : ℕ) (hn : 0 < n)
    (hfactor : ∀ E : FiniteGrp.{0}, Nat.card E = n → P E →
      ∃ (N : Subgroup E) (p r : ℕ) (_ : N.Normal),
        p.Prime ∧ 0 < r ∧ Nat.card N = p ^ r ∧
        Nonempty (N ≃* ElementaryAbelianCoordinates p r) ∧
        (∀ M : Subgroup E, M.Normal → M ≤ N → M = ⊥ ∨ M = N) ∧
        A (FiniteGrp.of (E ⧸ N))) :
    gWith P n ≤ ∑ d ∈ n.divisors.filter IsPrimePow,
      let q := n / d
      gWith A q * cost d q := by
  classical
  let D := n.divisors.filter IsPrimePow
  let B (d : ℕ) := HasElementaryChiefFactorWithQuotient A d.minFac
    (d.factorization d.minFac) (n / d)
  have hcover : gWith P n ≤ ∑ d : D, gWith (B d) n := by
    refine gWith_le_sum_of_cover _ (fun d : D => B d) _ ?_
    intro E hE hPE
    obtain ⟨N, p, r, hN, hp, hr, hcard, he, hmin, hA⟩ := hfactor E hE hPE
    let : N.Normal := hN
    have hprod : p ^ r * Nat.card (E ⧸ N) = n := by
      rw [← hcard, ← N.index_eq_card, N.card_mul_index, hE]
    have hd : p ^ r ∈ D := Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨⟨_, hprod.symm⟩, hn.ne'⟩,
        (isPrimePow_nat_iff _).mpr ⟨p, r, hp, hr, rfl⟩⟩
    have hQcard : Nat.card (E ⧸ N) = n / p ^ r := by
      rw [← hprod, Nat.mul_div_cancel_left _ (Nat.pow_pos hp.pos)]
    have hB : HasElementaryChiefFactorWithQuotient A p r (n / p ^ r) E :=
      ⟨N, hN, hQcard, hA, he, hmin⟩
    refine ⟨⟨p ^ r, hd⟩, ?_⟩
    change HasElementaryChiefFactorWithQuotient A (p ^ r).minFac
      ((p ^ r).factorization (p ^ r).minFac) (n / p ^ r) E
    rw [hp.pow_minFac hr.ne', hp.factorization_pow, Finsupp.single_eq_same]
    exact hB
  calc
    _ ≤ ∑ d : D, gWith (B d) n := hcover
    _ ≤ ∑ d : D, gWith A (n / d) * cost d (n / d) := by
      refine sum_le_sum fun d _ => ?_
      have hd := Finset.mem_filter.mp d.property
      have hp : (d : ℕ).minFac.Prime := Nat.minFac_prime hd.2.ne_one
      let : Fact (d : ℕ).minFac.Prime := ⟨hp⟩
      have hr := hp.factorization_pos_of_dvd hd.2.ne_zero (Nat.minFac_dvd (d : ℕ))
      have hpow := hd.2.minFac_pow_factorization_eq
      have hprod : (d : ℕ) * (n / d) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd.1)
      have h := gWith_elementary_chief_factor_with_quotient_le_of_bound A
        d.val.minFac (d.val.factorization d.val.minFac) (n / d) _ hr
        (hcost d.val.minFac (d.val.factorization d.val.minFac) (n / d) hr)
      rw [hpow, hprod] at h
      exact h
    _ = _ := Finset.sum_coe_sort D (fun d => gWith A (n / d) * cost d (n / d))

/-- The general irreducible extension bound summed over allowed chief factors. -/
theorem gWith_le_sum_elementary_chief_factors_of_cover
    (P A : FiniteGrp.{0} → Prop) (n : ℕ) (hn : 0 < n)
    (hfactor : ∀ E : FiniteGrp.{0}, Nat.card E = n → P E →
      ∃ (N : Subgroup E) (p r : ℕ) (_ : N.Normal),
        p.Prime ∧ 0 < r ∧ Nat.card N = p ^ r ∧
        Nonempty (N ≃* ElementaryAbelianCoordinates p r) ∧
        (∀ M : Subgroup E, M.Normal → M ≤ N → M = ⊥ ∨ M = N) ∧
        A (FiniteGrp.of (E ⧸ N))) :
    gWith P n ≤ ∑ d ∈ n.divisors.filter IsPrimePow,
      let q := n / d
      gWith A q * (q * d ^ (q.factorization d.minFac + 1).choose 2) :=
  gWith_le_sum_elementary_chief_factors_of_fixed_bounds P A defaultChiefFactorCost
    (defaultChiefFactorQuotientBounds A) n hn hfactor

/-- The solvable group count is bounded by a sum over prime-power chief
factor orders. Each term counts the corresponding solvable quotient classes
and their irreducible extensions. -/
theorem gWith_solvable_le_sum_chief_factors_of_fixed_bounds (cost : ℕ → ℕ → ℕ)
    (hcost : ElementaryChiefFactorQuotientBounds (fun Q => Group.IsSolvable Q) cost)
    (n : ℕ) (hn : 1 < n) :
    gWith (fun E => Group.IsSolvable E) n ≤
      ∑ d ∈ n.divisors.filter IsPrimePow,
        let q := n / d
        gWith (fun Q => Group.IsSolvable Q) q * cost d q := by
  refine gWith_le_sum_elementary_chief_factors_of_fixed_bounds _ _ cost hcost n (by omega) ?_
  intro E hE hsolvable
  let : Nontrivial E := Finite.one_lt_card_iff_nontrivial.mp (hE.symm ▸ hn)
  let : Group.IsSolvable E := hsolvable
  obtain ⟨N, p, r, hN, _, _, hmin, hp, hr, hcard, he⟩ :=
    exists_minimal_normal_elementary_abelian (⊤ : Subgroup E) top_ne_bot
  let : N.Normal := hN
  exact ⟨N, p, r, hN, hp, hr, hcard, he, hmin,
    inferInstanceAs (Group.IsSolvable (E ⧸ N))⟩

/-- The solvable group count using the general irreducible extension bound. -/
theorem gWith_solvable_le_sum_chief_factors (n : ℕ) (hn : 1 < n) :
    gWith (fun E => Group.IsSolvable E) n ≤
      ∑ d ∈ n.divisors.filter IsPrimePow,
        let q := n / d
        gWith (fun Q => Group.IsSolvable Q) q * (q * d ^ (q.factorization d.minFac + 1).choose 2) :=
  gWith_solvable_le_sum_chief_factors_of_fixed_bounds defaultChiefFactorCost
    (defaultChiefFactorQuotientBounds _) n hn

end Erdos1160

/-- info: 'Erdos1160.gWith_solvable_le_sum_chief_factors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_solvable_le_sum_chief_factors

/-- info: 'Erdos1160.gWith_elementary_chief_factor_with_quotient_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_elementary_chief_factor_with_quotient_le

/-- info: 'Erdos1160.gWith_le_sum_elementary_chief_factors_of_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_le_sum_elementary_chief_factors_of_cover

/-- info: 'Erdos1160.gWith_solvable_le_sum_chief_factors_of_fixed_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_solvable_le_sum_chief_factors_of_fixed_bounds
