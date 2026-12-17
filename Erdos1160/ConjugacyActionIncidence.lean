module

public import Mathlib.GroupTheory.Index

import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.GroupAction.ConjAct

/-!
# Incidences between a conjugacy class and a transitive action
-/

@[expose] public section

open MulAction
open scoped BigOperators

namespace Erdos1160

/-- Counting an equivariant relation by either coordinate compares its local
conjugacy class with the points related to a fixed representative. -/
theorem card_conjugate_relation_mul_card_centralizer {G X : Type*} [Group G] [Finite G]
    [Finite X] [MulAction G X] [IsPretransitive G X] (R : G → X → Prop)
    (hR : ∀ (g a : G) (x : X), R a x ↔ R (MulAut.conj g a) (g • x)) (t : G) (x : X) :
    Nat.card {a : G // IsConj t a ∧ R a x} * Nat.card (Subgroup.centralizer ({t} : Set G)) =
      Nat.card {y : X // R t y} * Nat.card (stabilizer G x) := by
  classical
  let C := conjugatesOf t
  let row (a : C) := {y : X // R a y}
  let col (y : X) := {a : G // IsConj t a ∧ R a y}
  let : Nonempty X := ⟨x⟩
  let : Fintype C := Fintype.ofFinite _
  let : Fintype X := Fintype.ofFinite _
  let swap : (Σ a : C, row a) ≃ Σ y : X, col y :=
    { toFun := fun ⟨a, y⟩ => ⟨y.val, a.val, a.property, y.property⟩
      invFun := fun ⟨y, a⟩ => ⟨⟨a.val, a.property.1⟩, y, a.property.2⟩
      left_inv := by rintro ⟨⟨a, ha⟩, ⟨y, hy⟩⟩; rfl
      right_inv := by rintro ⟨y, a, ha, hy⟩; rfl }
  have hrow (a : C) : Nat.card (row a) = Nat.card {y : X // R t y} := by
    obtain ⟨g, hg⟩ := isConj_iff.mp a.property
    have he (y : X) : R t y ↔ R a (MulAction.toPerm g y) := by
      have ha : MulAut.conj g t = (a : G) := hg
      simpa only [ha, MulAction.toPerm_apply] using hR g t y
    exact (Nat.card_congr ((MulAction.toPerm g).subtypeEquiv he)).symm
  have hcol (y : X) : Nat.card (col y) = Nat.card (col x) := by
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G x y
    let e := MulAut.conj g
    have he (a : G) : IsConj t a ∧ R a x ↔ IsConj t (e a) ∧ R (e a) y := by
      have ha : IsConj a (e a) := isConj_iff.mpr ⟨g, rfl⟩
      refine and_congr ⟨fun h => h.trans ha, fun h => h.trans ha.symm⟩ ?_
      simpa only [e, hg] using hR g a x
    exact (Nat.card_congr (e.toEquiv.subtypeEquiv he)).symm
  have hrows : Nat.card (Σ a : C, row a) = Nat.card C * Nat.card {y : X // R t y} := by
    rw [Nat.card_sigma]
    simp only [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card]
    rfl
  have hcols : Nat.card (Σ y : X, col y) = Nat.card X * Nat.card (col x) := by
    rw [Nat.card_sigma]
    simp only [hcol, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card]
    rfl
  have hinc := hcols.symm.trans ((Nat.card_congr swap).symm.trans hrows)
  have hC : Nat.card C * Nat.card (Subgroup.centralizer ({t} : Set G)) = Nat.card G := by
    rw [Nat.mul_comm]
    have h := (Subgroup.centralizer ({t} : Set G)).card_mul_index
    rwa [Subgroup.index_centralizer_eq_ncard, ← Nat.card_coe_set_eq] at h
  have hX : Nat.card X * Nat.card (stabilizer G x) = Nat.card G := by
    rw [Nat.mul_comm, ← index_stabilizer_of_transitive G x]
    exact (stabilizer G x).card_mul_index
  change Nat.card (col x) * Nat.card (Subgroup.centralizer ({t} : Set G)) =
    Nat.card {y : X // R t y} * Nat.card (stabilizer G x)
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := X))
  calc
    _ = (Nat.card X * Nat.card (col x)) * Nat.card (Subgroup.centralizer ({t} : Set G)) :=
      (Nat.mul_assoc _ _ _).symm
    _ = (Nat.card C * Nat.card {y : X // R t y}) *
          Nat.card (Subgroup.centralizer ({t} : Set G)) := by rw [hinc]
    _ = Nat.card {y : X // R t y} * Nat.card G := by rw [← hC]; ac_rfl
    _ = Nat.card X * (Nat.card {y : X // R t y} * Nat.card (stabilizer G x)) := by
      rw [← hX]
      ac_rfl

end Erdos1160

/-- info: 'Erdos1160.card_conjugate_relation_mul_card_centralizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_conjugate_relation_mul_card_centralizer
