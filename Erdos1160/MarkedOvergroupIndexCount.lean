module

public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.GroupTheory.Index
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Counting overgroups of a marked subgroup by relative index
-/

@[expose] public section

namespace Erdos1160

private theorem exists_relative_generating_finset {D : Type*} [Group D]
    (T : Subgroup D) (hT : T.index ≠ 0) :
    ∃ s : Finset D, T ⊔ Subgroup.closure (s : Set D) = ⊤ ∧
      s.card ≤ T.index.primeFactorsList.length := by
  classical
  by_cases ht : T = ⊤
  · exact ⟨∅, by simp [ht], by simp⟩
  have hn : ¬ ∀ x : D, x ∈ T := fun h => ht (eq_top_iff.mpr (fun x _ => h x))
  obtain ⟨x, hx⟩ := not_forall.mp hn
  let U := T ⊔ Subgroup.closure ({x} : Set D)
  have hTU : T < U := lt_of_le_of_ne le_sup_left fun he => hx (he ▸
    ((le_sup_right : Subgroup.closure ({x} : Set D) ≤ U) (Subgroup.subset_closure (Set.mem_singleton x))))
  have hi : T.relIndex U * U.index = T.index := Subgroup.relIndex_mul_index hTU.le
  have hpos : T.relIndex U * U.index ≠ 0 := hi ▸ hT
  have hrel := left_ne_zero_of_mul hpos
  have hU := right_ne_zero_of_mul hpos
  have hrel₁ : T.relIndex U ≠ 1 := fun he => hTU.not_ge (Subgroup.relIndex_eq_one.mp he)
  have hlen := (Nat.perm_primeFactorsList_mul hrel hU).length_eq
  rw [hi, List.length_append] at hlen
  have hr : 0 < (T.relIndex U).primeFactorsList.length :=
    List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil _).mpr (by omega))
  have hdec : U.index.primeFactorsList.length < T.index.primeFactorsList.length := by omega
  obtain ⟨s, hs, hc⟩ := exists_relative_generating_finset U hU
  refine ⟨insert x s, ?_, (Finset.card_insert_le _ _).trans (by omega)⟩
  simpa only [Finset.coe_insert, ← Set.singleton_union, Subgroup.closure_union, ← sup_assoc]
    using hs
termination_by T.index.primeFactorsList.length

/-- A subgroup of nonzero index generates the group together with at most one
element per prime factor of the index, counted with multiplicity. -/
theorem exists_relative_generating_tuple_of_index {D : Type*} [Group D]
    (T : Subgroup D) {q : ℕ} (hindex : T.index = q) (hq : q ≠ 0) :
    ∃ f : Fin q.primeFactorsList.length → D, T ⊔ Subgroup.closure (Set.range f) = ⊤ := by
  classical
  subst q
  obtain ⟨s, hs, hlen⟩ := exists_relative_generating_finset T hq
  have hc : Nat.card s ≤ T.index.primeFactorsList.length := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using hlen
  let i : s ↪ Fin T.index.primeFactorsList.length :=
    (Finite.equivFin s).toEmbedding.trans (Fin.castLEEmb hc)
  let f : Fin T.index.primeFactorsList.length → D := Function.extend i Subtype.val fun _ => 1
  refine ⟨f, top_unique ?_⟩
  rw [← hs]
  apply sup_le_sup_left
  apply Subgroup.closure_mono
  intro x hx
  exact ⟨i ⟨x, hx⟩, i.injective.extend_apply Subtype.val (fun _ => 1) ⟨x, hx⟩⟩

/-- An overgroup of a fixed marked subgroup is determined by the ambient
images of a tuple of relative generators. -/
theorem card_overgroups_of_relIndex_le {A : Type*} [Group A] [Finite A]
    (T : Subgroup A) {q : ℕ} (hq : q ≠ 0) :
    Nat.card {D : Subgroup A // T ≤ D ∧ T.relIndex D = q} ≤
      Nat.card A ^ q.primeFactorsList.length := by
  classical
  let X := {D : Subgroup A // T ≤ D ∧ T.relIndex D = q}
  let model (f : Fin q.primeFactorsList.length → A) := T ⊔ Subgroup.closure (Set.range f)
  have hcover (x : X) : ∃ f, model f = x.val := by
    let D := x.val
    obtain ⟨r, hr⟩ := exists_relative_generating_tuple_of_index (T.subgroupOf D) x.property.2 hq
    refine ⟨D.subtype ∘ r, ?_⟩
    have he := congrArg (Subgroup.map D.subtype) hr
    rw [Subgroup.map_sup, Subgroup.map_subgroupOf_eq_of_le x.property.1, MonoidHom.map_closure,
      Subgroup.map_top, Subgroup.range_subtype] at he
    simpa only [model, Set.range_comp] using he
  choose code hcode using hcover
  have hinj : Function.Injective code := fun x y h =>
    Subtype.ext ((hcode x).symm.trans ((congrArg model h).trans (hcode y)))
  simpa only [Nat.card_fun, Nat.card_fin] using Nat.card_le_card_of_injective code hinj

end Erdos1160

/-- info: 'Erdos1160.exists_relative_generating_tuple_of_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_relative_generating_tuple_of_index

/-- info: 'Erdos1160.card_overgroups_of_relIndex_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_overgroups_of_relIndex_le
