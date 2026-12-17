module

public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Lifting relators over a central cyclic kernel

Lift the old relators and correct their values by powers of a word for the
central generator. Add one power relation and one commutator relation
for each free generator.
-/

@[expose] public section

open Subgroup
open scoped commutatorElement

namespace Erdos1160

/-- A presentation lifts across a central cyclic extension by adding one
power relator and at most one commutator relator per generator. -/
theorem exists_central_extension_relators {I J E Q : Type*} [Group E] [Group Q]
    (e : FreeGroup I →* E) (he : Function.Surjective e)
    (π : E →* Q) {z : E} (hz : z ∈ center E) (hπ : π.ker = zpowers z)
    (r : J → FreeGroup I) (hr : (π.comp e).ker = normalClosure (Set.range r)) :
    ∃ r' : J ⊕ (I ⊕ Unit) → FreeGroup I, e.ker = normalClosure (Set.range r') := by
  classical
  obtain ⟨w, hw⟩ := he z
  have hrelator (j : J) : e (r j) ∈ zpowers z := by
    rw [← hπ, MonoidHom.mem_ker]
    have h : r j ∈ (π.comp e).ker := hr.symm ▸ subset_normalClosure (Set.mem_range_self j)
    exact h
  choose k hk using fun j : J => mem_zpowers_iff.mp (hrelator j)
  let r' : J ⊕ (I ⊕ Unit) → FreeGroup I
    | .inl j => r j * (w ^ k j)⁻¹
    | .inr (.inl i) => ⁅FreeGroup.of i, w⁆
    | .inr (.inr _) => w ^ orderOf z
  let R := normalClosure (Set.range r')
  have hRE : R ≤ e.ker := by
    apply normalClosure_le_normal
    rintro _ ⟨j | (i | _), rfl⟩
    · change e (r j * (w ^ k j)⁻¹) = 1
      rw [map_mul, map_inv, map_zpow, hw, hk, mul_inv_cancel]
    · change e ⁅FreeGroup.of i, w⁆ = 1
      rw [map_commutatorElement, hw]
      exact commutatorElement_eq_one_iff_commute.mpr (mem_center_iff.mp hz _)
    · change e (w ^ orderOf z) = 1
      rw [map_pow, hw, pow_orderOf_eq_one]
  let u := QuotientGroup.mk' R
  have hzero (j : J ⊕ (I ⊕ Unit)) : u (r' j) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (subset_normalClosure (Set.mem_range_self j))
  have hcentralizer : (⊤ : Subgroup (FreeGroup I)) ≤ (centralizer {u w}).comap u := by
    rw [← FreeGroup.closure_range_of I, closure_le]
    rintro _ ⟨i, rfl⟩
    change u (FreeGroup.of i) ∈ centralizer {u w}
    apply mem_centralizer_singleton_iff.mpr
    apply commutatorElement_eq_one_iff_commute.mp
    rw [← map_commutatorElement]
    exact hzero (.inr (.inl i))
  have hcenter : u w ∈ center (FreeGroup I ⧸ R) := by
    apply mem_center_iff.mpr
    intro x
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective R x
    exact mem_centralizer_singleton_iff.mp (hcentralizer (mem_top y))
  let P := zpowers (u w)
  let : P.Normal := normal_of_le_center (zpowers_le.mpr hcenter)
  have hQP : (π.comp e).ker ≤ P.comap u := by
    rw [hr]
    apply normalClosure_le_normal
    rintro _ ⟨j, rfl⟩
    change u (r j) ∈ P
    have h := hzero (.inl j)
    change u (r j * (w ^ k j)⁻¹) = 1 at h
    rw [map_mul, map_inv, map_zpow, mul_inv_eq_one] at h
    rw [h]
    exact zpow_mem (mem_zpowers (u w)) _
  have hpower : (u w) ^ orderOf z = 1 :=
    (map_pow u w (orderOf z)).symm.trans (hzero (.inr (.inr ())))
  refine ⟨r', le_antisymm ?_ hRE⟩
  intro x hx
  have hxQ : x ∈ (π.comp e).ker := by
    change π (e x) = 1
    rw [MonoidHom.mem_ker.mp hx, map_one]
  obtain ⟨l, hl⟩ := mem_zpowers_iff.mp (hQP hxQ)
  have hzpow : z ^ l = 1 := by
    have h := congrArg (QuotientGroup.lift R e hRE) hl
    simpa only [map_zpow, u, QuotientGroup.mk'_apply, QuotientGroup.lift_mk, hw,
      MonoidHom.mem_ker.mp hx] using h
  obtain ⟨a, rfl⟩ := orderOf_dvd_iff_zpow_eq_one.mpr hzpow
  have h := hl.symm.trans (by rw [zpow_mul, zpow_natCast, hpower, one_zpow])
  exact (QuotientGroup.eq_one_iff _).mp h

end Erdos1160

/-- info: 'Erdos1160.exists_central_extension_relators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_central_extension_relators
