module

public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Group

/-!
# Word sections adapted to a cyclic subgroup

Choose a word at one representative of each left coset. Extend it along
the cyclic subgroup by powers of its fixed generator. When a lift
respects that generator's order, its section respects right
multiplication by the generator.
-/

@[expose] public section

namespace Erdos1160

universe w

/-- A word section can be chosen so that all generator lifts whose order
divides the quotient generator's order give identical right transitions. -/
theorem exists_wordSection_with_right_generator {Q ι : Type*} [Group Q]
    (q : ι → Q) (hq : Subgroup.closure (Set.range q) = ⊤) (i : ι) :
    ∃ word : Q → FreeGroup ι,
      (∀ u, FreeGroup.lift q (word u) = u) ∧
      ∀ (E : Type w) [Group E] (l : ι → E), orderOf (l i) ∣ orderOf (q i) →
        ∀ u, FreeGroup.lift l (word (u * q i)) = FreeGroup.lift l (word u) * l i := by
  classical
  let z := q i
  let Z := Subgroup.zpowers z
  let rep (u : Q) : Q := Quotient.out (QuotientGroup.mk u : Q ⧸ Z)
  have hmem (u : Q) : (rep u)⁻¹ * u ∈ Z :=
    QuotientGroup.eq.mp (Quotient.out_eq (QuotientGroup.mk u : Q ⧸ Z))
  choose k hk using fun u => Subgroup.mem_zpowers_iff.mp (hmem u)
  let v (u : Q) := Function.surjInv
    (FreeGroup.lift_surjective_iff_closure_range_eq_top.mpr hq) (rep u)
  have hv (u : Q) : FreeGroup.lift q (v u) = rep u := by
    dsimp [v]
    exact Function.surjInv_eq _ _
  let word (u : Q) := v u * (FreeGroup.of i : FreeGroup ι) ^ k u
  refine ⟨word, ?_, ?_⟩
  · intro u
    change FreeGroup.lift q (v u * (FreeGroup.of i : FreeGroup ι) ^ k u) = u
    rw [map_mul, map_zpow, FreeGroup.lift_apply_of, hv, show q i = z from rfl, hk]
    group
  · intro E _ l hdiv u
    change FreeGroup.lift l (word (u * z)) = FreeGroup.lift l (word u) * l i
    have hrep : rep (u * z) = rep u := by
      have hcoset : (QuotientGroup.mk u : Q ⧸ Z) = QuotientGroup.mk (u * z) := by
        apply QuotientGroup.eq.mpr
        simpa only [← mul_assoc, inv_mul_cancel, one_mul] using Subgroup.mem_zpowers z
      exact congrArg Quotient.out hcoset.symm
    have hvz : v (u * z) = v u := by simp only [v, hrep]
    have hz : z ^ k (u * z) = z ^ (k u + 1) := by
      rw [zpow_add, zpow_one, hk, hk, hrep, mul_assoc]
    have hd : (orderOf z : ℤ) ∣ k (u * z) - (k u + 1) :=
      orderOf_dvd_sub_iff_zpow_eq_zpow.mpr hz
    have hl : l i ^ k (u * z) = l i ^ (k u + 1) :=
      orderOf_dvd_sub_iff_zpow_eq_zpow.mp
        ((Int.natCast_dvd_natCast.mpr hdiv).trans hd)
    simp only [word, map_mul, map_zpow, FreeGroup.lift_apply_of]
    rw [hvz, hl, zpow_add, zpow_one, mul_assoc]

end Erdos1160

/-- info: 'Erdos1160.exists_wordSection_with_right_generator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_wordSection_with_right_generator
