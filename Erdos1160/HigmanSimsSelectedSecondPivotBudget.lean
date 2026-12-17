module

public import Erdos1160.HigmanSimsSelectedSecondPivotRows

import Mathlib.Data.Sym.Card
import Mathlib.Order.Sym2

/-!
# Counting first-layer rows after the defining pairs are fixed
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

private abbrev StrictFirstPair (I : Type*) [LT I] := {p : I × I // p.1 < p.2}

private theorem card_strictFirstPair (I : Type*) [LinearOrder I] [Fintype I] :
    Fintype.card (StrictFirstPair I) = (Fintype.card I).choose 2 := by
  classical
  let f (p : StrictFirstPair I) : {q : Sym2 I // ¬ q.IsDiag} :=
    ⟨Sym2.mk p.val.1 p.val.2, fun h => p.property.ne (Sym2.mk_isDiag_iff.mp h)⟩
  have hinj : Function.Injective f := by
    intro p q h
    have he : (⟨p.val, p.property.le⟩ : {v : I × I // v.1 ≤ v.2}) =
        ⟨q.val, q.property.le⟩ :=
      Sym2.sortEquiv.symm.injective (congrArg Subtype.val h)
    exact Subtype.ext (congrArg (fun z : {v : I × I // v.1 ≤ v.2} => z.val) he)
  have hsurj : Function.Surjective f := by
    intro p
    let q := Sym2.sortEquiv p.val
    have hq : Sym2.mk q.val.1 q.val.2 = p.val := Sym2.sortEquiv.symm_apply_apply p.val
    have hlt : q.val.1 < q.val.2 := lt_of_le_of_ne q.property fun h =>
      p.property (hq ▸ Sym2.mk_isDiag_iff.mpr h)
    exact ⟨⟨q.val, hlt⟩, Subtype.ext hq⟩
  rw [Fintype.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩), Sym2.card_subtype_not_diag]

/-- The global core labels factor through the ordered labels of the first layer. -/
theorem SimsWeightChartLayout.exists_firstCoreLabels {n s : ℕ} (layout : SimsWeightChartLayout n 1)
    (core : Fin s ↪o Fin n) (hw : ∀ k, layout.weight (core k) = 1) :
    ∃ localCore : Fin s ↪o Fin (layout.layerSize 1), ∀ k,
      layout.locate 1 (localCore k) = core k := by
  choose position hposition using fun k => layout.locate_of_weight (hw k)
  refine ⟨OrderEmbedding.ofStrictMono position ?_, hposition⟩
  intro i j hij
  apply (layout.locate 1).lt_iff_lt.mp
  rw [hposition i, hposition j]
  exact core.strictMono hij

/-- A stored first-layer pair with at least one endpoint in the core. -/
abbrev SimsFirstPairWithCoreEndpoint {d s : ℕ} (core : Fin s ↪o Fin d) :=
  {p : {q : Fin d × Fin d // q.1 < q.2} //
    p.val.1 ∈ Set.range core.toEmbedding ∨ p.val.2 ∈ Set.range core.toEmbedding}

/-- Removing the pairs with two outside endpoints leaves the exact
first-layer budget indexed by the core. -/
theorem card_simsFirstPairWithCoreEndpoint {d s : ℕ} (core : Fin s ↪o Fin d) :
    Nat.card (SimsFirstPairWithCoreEndpoint core) = d.choose 2 - (d - s).choose 2 := by
  classical
  let S := StrictFirstPair (Fin d)
  let C : Set S := {p | p.val.1 ∈ Set.range core.toEmbedding ∨ p.val.2 ∈ Set.range core.toEmbedding}
  let O : Set (Fin d) := (Set.range core.toEmbedding)ᶜ
  let e : StrictFirstPair O ≃ ↥Cᶜ :=
    { toFun := fun p => ⟨⟨(p.val.1.val, p.val.2.val), p.property⟩,
        fun h => h.elim p.val.1.property p.val.2.property⟩
      invFun := fun q => ⟨(⟨q.val.val.1, fun h => q.property (Or.inl h)⟩,
        ⟨q.val.val.2, fun h => q.property (Or.inr h)⟩), q.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hO : Fintype.card O = d - s := by
    change Fintype.card ((Set.range core.toEmbedding)ᶜ : Set (Fin d)) = d - s
    rw [Fintype.card_compl_set, Fintype.card_range core.toEmbedding, Fintype.card_fin, Fintype.card_fin]
  have hOutside : Fintype.card ↥Cᶜ = (d - s).choose 2 :=
    (Fintype.card_congr e.symm).trans ((card_strictFirstPair O).trans (congrArg (fun n : ℕ => n.choose 2) hO))
  rw [Nat.card_eq_fintype_card]
  change Fintype.card C = _
  calc
    _ = Fintype.card S - Fintype.card ↥Cᶜ := by
      simpa only [compl_compl] using Fintype.card_compl_set Cᶜ
    _ = _ := by rw [card_strictFirstPair, Fintype.card_fin, hOutside]

/-- A stored first-layer pair whose two endpoints lie outside the core. -/
abbrev SimsFirstPairOutsideCore {d s : ℕ} (core : Fin s ↪o Fin d) :=
  {p : ((Set.range core.toEmbedding)ᶜ : Set (Fin d)) × ((Set.range core.toEmbedding)ᶜ : Set (Fin d)) //
    p.1 < p.2}

theorem card_simsFirstPairOutsideCore {d s : ℕ} (core : Fin s ↪o Fin d) :
    Nat.card (SimsFirstPairOutsideCore core) = (d - s).choose 2 := by
  classical
  let O : Set (Fin d) := (Set.range core.toEmbedding)ᶜ
  have hO : Fintype.card O = d - s := by
    change Fintype.card ((Set.range core.toEmbedding)ᶜ : Set (Fin d)) = d - s
    rw [Fintype.card_compl_set, Fintype.card_range core.toEmbedding, Fintype.card_fin, Fintype.card_fin]
  rw [Nat.card_eq_fintype_card]
  change Fintype.card (StrictFirstPair O) = _
  rw [card_strictFirstPair, hO]

/-- The paid first-layer positions exclude exactly the distinct defining pivots. -/
theorem card_simsFirstPairWithCoreEndpoint_without_pivots {d s r : ℕ}
    (core : Fin s ↪o Fin d) (e : Fin r ↪ SimsFirstPairWithCoreEndpoint core) :
    Nat.card ((Set.range e)ᶜ : Set (SimsFirstPairWithCoreEndpoint core)) =
      d.choose 2 - (d - s).choose 2 - r := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_compl_set, Fintype.card_range e, Fintype.card_fin,
    ← Nat.card_eq_fintype_card, card_simsFirstPairWithCoreEndpoint core]

/-- Fixed values at distinct defining first-layer cells remove one free
entry per pivot from the first-layer part of the coefficient array. -/
theorem card_simsFirstPairArrays_fixedPivots {d s r : ℕ} {D : Type*} [Finite D]
    (core : Fin s ↪o Fin d) (e : Fin r ↪ SimsFirstPairWithCoreEndpoint core)
    (M : Set (SimsFirstPairWithCoreEndpoint core → D)) (value : Fin r → D)
    (hfixed : ∀ x : M, ∀ j, x.val (e j) = value j) :
    Nat.card M ≤ Nat.card D ^ (d.choose 2 - (d - s).choose 2 - r) := by
  classical
  let I := SimsFirstPairWithCoreEndpoint core
  let O : Set I := (Set.range e)ᶜ
  let restrict (x : M) (p : O) := x.val p.val
  have hinj : Function.Injective restrict := by
    intro x y h
    apply Subtype.ext
    funext p
    by_cases hp : p ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hp
      exact (hfixed x j).trans (hfixed y j).symm
    · exact congrFun h (⟨p, hp⟩ : O)
  have hO : Nat.card O = d.choose 2 - (d - s).choose 2 - r :=
    card_simsFirstPairWithCoreEndpoint_without_pivots core e
  exact (Nat.card_le_card_of_injective restrict hinj).trans_eq (by rw [Nat.card_fun, hO])

end Erdos1160.Higman
