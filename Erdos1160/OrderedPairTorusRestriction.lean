module

public import Erdos1160.MarkedTorusOuterBound
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import Mathlib.Data.Fintype.CardEmbedding

/-!
# Restricting a pointwise stabilizer to the complement of its ordered pair
-/

@[expose] public section

open Equiv MulAction Subgroup

namespace Erdos1160

/-- A pointwise stabilizer in a faithful action acts faithfully on the
complement of the marked set. -/
theorem injective_fixingSubgroup_restriction {A X : Type*} [Group A] [MulAction A X]
    [FaithfulSMul A X] (D : Set X) : Function.Injective
      (toPermHom (fixingSubgroup A D) (SubMulAction.ofFixingSubgroup A D)) := by
  intro u v h
  apply Subtype.ext
  apply eq_of_smul_eq_smul (α := X)
  intro x
  by_cases hx : x ∈ D
  · exact ((mem_fixingSubgroup_iff A).mp u.property x hx).trans
      (((mem_fixingSubgroup_iff A).mp v.property x hx).symm)
  · let t : SubMulAction.ofFixingSubgroup A D := ⟨x, hx⟩
    exact congrArg Subtype.val (DFunLike.congr_fun h t)

/-- The orbit of an ordered pair of distinct points has at most `n(n−1)`
points on a set of size `n`. -/
theorem fixingSubgroup_ordered_pair_index_le {A X : Type*} [Group A] [MulAction A X]
    [Finite X] (e : Fin 2 ↪ X) : (fixingSubgroup A (Set.range e)).index ≤
      Nat.card X * (Nat.card X - 1) := by
  classical
  let := Fintype.ofFinite X
  have hEq : fixingSubgroup A (Set.range e) = stabilizer A e := by
    ext a
    rw [mem_fixingSubgroup_iff, mem_stabilizer_iff]
    constructor
    · intro h
      exact Function.Embedding.ext fun i => h _ ⟨i, rfl⟩
    · rintro h _ ⟨i, rfl⟩
      exact DFunLike.congr_fun h i
  rw [hEq, index_stabilizer]
  refine (Set.ncard_le_card _).trans_eq ?_
  simp [Nat.card_eq_fintype_card, Nat.descFactorial_succ, mul_comm]

/-- The restricted inner permutations form a normal subgroup in the
restricted pointwise stabilizer. Identifying that single subgroup with
the scalar torus suffices to control every outer automorphism. -/
theorem mul_card_outer_le_of_restricted_inner_torus {G X Y : Type*} [Group G] [Finite G]
    [Finite X] [Finite Y] [MulAction (MulAut G) X] [FaithfulSMul (MulAut G) X]
    (e : Fin 2 ↪ X) (E : SubMulAction.ofFixingSubgroup (MulAut G) (Set.range e) ≃ Y)
    (s : Perm Y) {m : ℕ} (hsize : m * (Nat.card X * (Nat.card X - 1)) ≤ Nat.card G)
    (hconj : Function.Injective (MulAut.conj (G := G)))
    (himage : let H := fixingSubgroup (MulAut G) (Set.range e)
      let f := E.permCongrHom.toMonoidHom.comp (toPermHom H (SubMulAction.ofFixingSubgroup (MulAut G) (Set.range e)))
      ((MulAut.conj (G := G)).range.subgroupOf H).map f = zpowers s) :
    m * Nat.card (OuterAutomorphismGroup G) ≤ Nat.card (normalizer (zpowers s : Set (Perm Y))) := by
  let D := Set.range e
  let H := fixingSubgroup (MulAut G) D
  let K := (MulAut.conj (G := G)).range.subgroupOf H
  let f := E.permCongrHom.toMonoidHom.comp (toPermHom H (SubMulAction.ofFixingSubgroup (MulAut G) D))
  change K.map f = zpowers s at himage
  have hN : f.range ≤ normalizer (zpowers s : Set (Perm Y)) := by
    rw [← himage, MonoidHom.range_eq_map]
    have hnormal : normalizer (K : Set H) = ⊤ := K.normalizer_eq_top
    rw [← hnormal]
    exact Subgroup.le_normalizer_map f
  have hf := E.permCongrHom.injective.comp (injective_fixingSubgroup_restriction D)
  exact mul_card_outer_le_torus_normalizer H s f hf hN hconj
    ((Nat.mul_le_mul_left m (fixingSubgroup_ordered_pair_index_le e)).trans hsize)

end Erdos1160
