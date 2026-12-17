module

public import Erdos1160.HigmanSimsActualWeightChart
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Sigma

meta import Lean.Elab.Tactic.Omega

/-!
# Flattening the ordered marks of the weight layers
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open scoped BigOperators

open OrderDual Subgroup PrimePresentation

/-- A position consists of a reverse weight index and a position in that layer. -/
abbrev SimsFlatWeightSlot (k L : ℕ) (size : ℕ → ℕ) :=
  Lex (Σ t : (Fin L)ᵒᵈ, Fin (size (k + (ofDual t).val)))

/-- The flattened index has exactly the sum of the layer sizes. -/
theorem card_simsFlatWeightSlot (k L : ℕ) (size : ℕ → ℕ) :
    Fintype.card (SimsFlatWeightSlot k L size) = ∑ i : Fin L, size (k + i.val) := by
  simp only [SimsFlatWeightSlot, Fintype.card_lex, Fintype.card_sigma, Fintype.card_fin]
  exact Fintype.sum_equiv (ofDual : (Fin L)ᵒᵈ ≃ Fin L) _ _ fun _ => rfl

/-- The weight of a position in the finite lexicographic index. -/
def simsFlatSlotWeight {k L : ℕ} {size : ℕ → ℕ} (a : SimsFlatWeightSlot k L size) : ℕ :=
  k + (ofDual (ofLex a).1).val

theorem simsFlatSlotWeight_mem {k L : ℕ} {size : ℕ → ℕ} (a : SimsFlatWeightSlot k L size) :
    k ≤ simsFlatSlotWeight a ∧ simsFlatSlotWeight a < k + L := by
  exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (ofDual (ofLex a).1).isLt _⟩

theorem simsFlatSlotWeight_antitone {k L : ℕ} {size : ℕ → ℕ} :
    Antitone (simsFlatSlotWeight (k := k) (L := L) (size := size)) := by
  intro a b hab
  change k + (ofDual (ofLex b).1).val ≤ k + (ofDual (ofLex a).1).val
  rcases Sigma.Lex.le_def.mp hab with h | ⟨h, _⟩
  · have h' : (ofDual (ofLex b).1).val < (ofDual (ofLex a).1).val := h
    exact Nat.add_le_add_left h'.le _
  · have h' : (ofLex a).1 = (ofLex b).1 := h
    rw [h']

/-- Enumerate exactly the actual positions in decreasing weight and increasing
order within each layer. -/
noncomputable def simsFlatSlotOrder (k L : ℕ) (size : ℕ → ℕ) :
    Fin (Fintype.card (SimsFlatWeightSlot k L size)) ≃o SimsFlatWeightSlot k L size :=
  Fintype.orderIsoFinOfCardEq _ rfl

/-- Put a layer-local position into the finite lexicographic index. -/
def simsFlatSlotAt {k L : ℕ} (size : ℕ → ℕ) (j : ℕ)
    (hj : k ≤ j ∧ j < k + L) (p : Fin (size j)) : SimsFlatWeightSlot k L size :=
  toLex ⟨toDual (⟨j - k, by omega⟩ : Fin L),
    Fin.cast (congrArg size (Nat.add_sub_of_le hj.1).symm) p⟩

theorem simsFlatSlotAt_weight {k L : ℕ} (size : ℕ → ℕ) (j : ℕ)
    (hj : k ≤ j ∧ j < k + L) (p : Fin (size j)) :
    simsFlatSlotWeight (simsFlatSlotAt size j hj p) = j :=
  Nat.add_sub_of_le hj.1

theorem simsFlatSlotAt_strictMono {k L : ℕ} (size : ℕ → ℕ) (j : ℕ)
    (hj : k ≤ j ∧ j < k + L) : StrictMono (simsFlatSlotAt size j hj) := by
  intro a b hab
  apply Sigma.Lex.lt_def.mpr
  exact Or.inr ⟨rfl, hab⟩

theorem simsFlatSlotAt_recover {k L : ℕ} {size : ℕ → ℕ} (a : SimsFlatWeightSlot k L size) :
    simsFlatSlotAt size (simsFlatSlotWeight a) (simsFlatSlotWeight_mem a) (ofLex a).2 = a := by
  apply ofLex.injective
  have hfirst : (ofLex (simsFlatSlotAt size (simsFlatSlotWeight a)
      (simsFlatSlotWeight_mem a) (ofLex a).2)).1 = (ofLex a).1 := by
    apply ofDual.injective
    apply Fin.ext
    change k + (ofDual (ofLex a).1).val - k = (ofDual (ofLex a).1).val
    omega
  apply Sigma.ext hfirst
  exact (Fin.heq_ext_iff (congrArg (fun t : (Fin L)ᵒᵈ => size (k + (ofDual t).val)) hfirst)).mpr rfl

private theorem simsEvalFinCast {β : Type*} (size : ℕ → ℕ)
    (f : ∀ j, Fin (size j) → β) {j j' : ℕ} (h : j' = j) (p : Fin (size j)) :
    f j' (Fin.cast (congrArg size h.symm) p) = f j p := by
  cases h
  rfl

/-- Evaluating the marks at a relabeled layer position gives the original
layer-local mark. -/
theorem simsFlatSlotAt_eval {β : Type*} {k L : ℕ} (size : ℕ → ℕ)
    (f : ∀ j, Fin (size j) → β) (j : ℕ) (hj : k ≤ j ∧ j < k + L) (p : Fin (size j)) :
    f (simsFlatSlotWeight (simsFlatSlotAt size j hj p)) (ofLex (simsFlatSlotAt size j hj p)).2 =
      f j p :=
  simsEvalFinCast size f (Nat.add_sub_of_le hj.1) p

/-- Locate the entire layer in the global order. Layers outside the finite
window have no positions. -/
noncomputable def simsFlatWeightLocate {k L : ℕ} (size : ℕ → ℕ)
    (hzero : ∀ j, ¬ (k ≤ j ∧ j < k + L) → size j = 0) (j : ℕ) :
    Fin (size j) ↪o Fin (Fintype.card (SimsFlatWeightSlot k L size)) :=
  if hj : k ≤ j ∧ j < k + L then
    (OrderEmbedding.ofStrictMono (simsFlatSlotAt size j hj) (simsFlatSlotAt_strictMono size j hj)).trans
      (simsFlatSlotOrder k L size).symm.toOrderEmbedding
  else
    OrderEmbedding.ofStrictMono
      (fun p => Fin.elim0 (Fin.cast (hzero j hj) p))
      (by intro p _ _; exact Fin.elim0 (Fin.cast (hzero j hj) p))

theorem simsFlatWeightLocate_apply {k L : ℕ} (size : ℕ → ℕ)
    (hzero : ∀ j, ¬ (k ≤ j ∧ j < k + L) → size j = 0) (j : ℕ)
    (hj : k ≤ j ∧ j < k + L) (p : Fin (size j)) :
    simsFlatWeightLocate size hzero j p = (simsFlatSlotOrder k L size).symm (simsFlatSlotAt size j hj p) := by
  rw [simsFlatWeightLocate, dite_eq_left hj]
  rfl

/-- Finite decreasing-weight layout with the original sizes and within-layer order. -/
noncomputable def simsFlattenedWeightLayout {k L : ℕ} (hk : 0 < k) (size : ℕ → ℕ)
    (hzero : ∀ j, ¬ (k ≤ j ∧ j < k + L) → size j = 0) :
    SimsWeightChartLayout (Fintype.card (SimsFlatWeightSlot k L size)) k where
  weight a := simsFlatSlotWeight (simsFlatSlotOrder k L size a)
  positive := hk
  min_weight a := (simsFlatSlotWeight_mem (simsFlatSlotOrder k L size a)).1
  antitone_weight := simsFlatSlotWeight_antitone.comp_monotone (simsFlatSlotOrder k L size).monotone
  layerSize := size
  locate := simsFlatWeightLocate size hzero
  locate_weight j p := by
    by_cases hj : k ≤ j ∧ j < k + L
    · rw [simsFlatWeightLocate_apply size hzero j hj, OrderIso.apply_symm_apply]
      exact simsFlatSlotAt_weight size j hj p
    · exact Fin.elim0 (Fin.cast (hzero j hj) p)
  locate_cover a := by
    let s := simsFlatSlotOrder k L size a
    refine ⟨(ofLex s).2, ?_⟩
    change simsFlatWeightLocate size hzero (simsFlatSlotWeight s) (ofLex s).2 = a
    calc
      _ = (simsFlatSlotOrder k L size).symm
        (simsFlatSlotAt size (simsFlatSlotWeight s) (simsFlatSlotWeight_mem s) (ofLex s).2) :=
        simsFlatWeightLocate_apply size hzero (simsFlatSlotWeight s) (simsFlatSlotWeight_mem s) (ofLex s).2
      _ = (simsFlatSlotOrder k L size).symm s := congrArg _ (simsFlatSlotAt_recover s)
      _ = a := (simsFlatSlotOrder k L size).symm_apply_apply a

variable {G : Type*} [Group G]

/-- Place each actual mark at its position in the flattened order. -/
noncomputable def simsFlattenedWeightMark {k L : ℕ} (size : ℕ → ℕ)
    (mark : ∀ j, Fin (size j) → simsWeightSubgroup G j) :
    Fin (Fintype.card (SimsFlatWeightSlot k L size)) → simsWeightSubgroup G k :=
  fun a =>
    let s := simsFlatSlotOrder k L size a
    ⟨mark (simsFlatSlotWeight s) (ofLex s).2,
      simsWeightSubgroup_antitone (simsFlatSlotWeight_mem s).1
        (mark (simsFlatSlotWeight s) (ofLex s).2).property⟩

theorem simsFlattenedWeightMark_locate {k L : ℕ} (hk : 0 < k) (size : ℕ → ℕ)
    (hzero : ∀ j, ¬ (k ≤ j ∧ j < k + L) → size j = 0)
    (mark : ∀ j, Fin (size j) → simsWeightSubgroup G j) (j : ℕ) (p : Fin (size j)) :
    (simsFlattenedWeightMark (L := L) size mark ((simsFlattenedWeightLayout hk size hzero).locate j p) : G) =
      (mark j p : G) := by
  by_cases hj : k ≤ j ∧ j < k + L
  · change (simsFlattenedWeightMark (L := L) size mark (simsFlatWeightLocate size hzero j p) : G) = _
    rw [simsFlatWeightLocate_apply size hzero j hj]
    let O := simsFlatSlotOrder k L size
    change (mark (simsFlatSlotWeight (O (O.symm (simsFlatSlotAt size j hj p))))
      (ofLex (O (O.symm (simsFlatSlotAt size j hj p)))).2 : G) = _
    rw [O.apply_symm_apply]
    exact simsFlatSlotAt_eval size (fun d q => (mark d q : G)) j hj p
  · exact Fin.elim0 (Fin.cast (hzero j hj) p)

theorem simsFlattenedWeightMark_weight {k L : ℕ} (hk : 0 < k) (size : ℕ → ℕ)
    (hzero : ∀ j, ¬ (k ≤ j ∧ j < k + L) → size j = 0)
    (mark : ∀ j, Fin (size j) → simsWeightSubgroup G j) :
    ∀ a, (simsFlattenedWeightMark (L := L) size mark a : G) ∈
      simsWeightSubgroup G ((simsFlattenedWeightLayout hk size hzero).weight a) :=
  fun a => (mark (simsFlatSlotWeight (simsFlatSlotOrder k L size a))
    (ofLex (simsFlatSlotOrder k L size a)).2).property

/-- The projection of the flattened tuple at a given weight is the
original projected sorted tuple at that weight. -/
theorem simsFlattenedWeightChart_projectedMarks {k L : ℕ} (hk : 0 < k) (size : ℕ → ℕ)
    (hzero : ∀ j, ¬ (k ≤ j ∧ j < k + L) → size j = 0)
    (mark : ∀ j, Fin (size j) → simsWeightSubgroup G j) (j : ℕ) :
    simsWeightChartProjectedMarks (simsFlattenedWeightLayout hk size hzero)
      (simsFlattenedWeightMark (L := L) size mark) (simsFlattenedWeightMark_weight hk size hzero mark) j =
      simsWeightStripMap G j (j + 1) ∘ mark j := by
  funext p
  apply congrArg (simsWeightStripMap G j (j + 1))
  apply Subtype.ext
  exact simsFlattenedWeightMark_locate hk size hzero mark j p

/-- Assemble the original layer marks, generators, and radices into one
actual chart with the same local radix exponents. -/
noncomputable def simsFlattenedWeightChart {k L : ℕ} (hk : 0 < k) (size : ℕ → ℕ)
    (hzero : ∀ j, ¬ (k ≤ j ∧ j < k + L) → size j = 0)
    (mark : ∀ j, Fin (size j) → simsWeightSubgroup G j)
    (radixExponent : ∀ j, Fin (size j) → ℕ)
    (hgen : ∀ j, k ≤ j → closure (Set.range (simsWeightStripMap G j (j + 1) ∘ mark j)) = ⊤)
    (hidx : ∀ j, k ≤ j → ∀ p : Fin (size j),
      (generatorPrefix (simsWeightStripMap G j (j + 1) ∘ mark j) p.val).relIndex
        (generatorPrefix (simsWeightStripMap G j (j + 1) ∘ mark j) (p.val + 1)) =
          2 ^ radixExponent j p) :
    SimsActualWeightChart G (simsFlattenedWeightLayout hk size hzero) where
  mark := simsFlattenedWeightMark (L := L) size mark
  mark_weight := simsFlattenedWeightMark_weight hk size hzero mark
  layer_generates j hj := by
    rw [simsFlattenedWeightChart_projectedMarks]
    exact hgen j hj
  radixExponent := radixExponent
  layer_relIndex j hj p := by
    rw [simsFlattenedWeightChart_projectedMarks]
    exact hidx j hj p

end Erdos1160.Higman
