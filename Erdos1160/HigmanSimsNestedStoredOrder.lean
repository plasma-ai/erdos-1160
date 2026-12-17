module

public import Erdos1160.HigmanSimsStoredRowRestriction

import Mathlib.Data.List.Sort

/-!
# Coherence of nested restrictions of a stored word order
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- Restricting twice relabels the stored order exactly as restriction
along the composite embedding does. -/
theorem simsRestrictStoredOrder_trans {n m l : ℕ} (f : Fin l ↪ Fin m) (e : Fin m ↪ Fin n)
    (ord : List (Fin n)) :
    simsRestrictStoredOrder f (simsRestrictStoredOrder e ord) =
      simsRestrictStoredOrder (f.trans e) ord := by
  classical
  have hmem (a : Fin m) : e a ∈ Set.range (f.trans e) ↔ a ∈ Set.range f := by
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i, e.injective hi⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i, rfl⟩
  have hsub (a : Fin n) (ha : a ∈ Set.range (f.trans e)) : a ∈ Set.range e := by
    obtain ⟨i, rfl⟩ := ha
    exact ⟨f i, rfl⟩
  have hp : (fun a : Fin m => decide (e a ∈ Set.range (f.trans e))) =
      (fun a : Fin m => decide (a ∈ Set.range f)) := by
    funext a
    simp only [hmem a]
  have hfilter : (ord.filter (fun a => decide (a ∈ Set.range e))).filter
      (fun a => decide (a ∈ Set.range (f.trans e))) =
      ord.filter (fun a => decide (a ∈ Set.range (f.trans e))) := by
    rw [List.filter_filter]
    apply congrArg fun p : Fin n → Bool => ord.filter p
    funext a
    by_cases ha : a ∈ Set.range (f.trans e)
    · simp only [ha, hsub a ha, decide_true, Bool.and_true]
    · simp only [ha, decide_false, Bool.false_and]
  apply List.map_injective_iff.mpr (f.trans e).injective
  calc
    _ = ((simsRestrictStoredOrder f (simsRestrictStoredOrder e ord)).map f).map e := List.map_map.symm
    _ = ((simsRestrictStoredOrder e ord).filter (fun a => decide (a ∈ Set.range f))).map e := by
      rw [simsRestrictStoredOrder_map]
    _ = ((simsRestrictStoredOrder e ord).map e).filter (fun a => decide (a ∈ Set.range (f.trans e))) := by
      rw [List.filter_map]
      change ((simsRestrictStoredOrder e ord).filter (fun a => decide (a ∈ Set.range f))).map e =
        ((simsRestrictStoredOrder e ord).filter (fun a => decide (e a ∈ Set.range (f.trans e)))).map e
      rw [hp]
    _ = ord.filter (fun a => decide (a ∈ Set.range (f.trans e))) := by
      rw [simsRestrictStoredOrder_map, hfilter]
    _ = _ := (simsRestrictStoredOrder_map (f.trans e) ord).symm

/-- Restricting the natural label order gives the natural order of the retained labels. -/
theorem simsRestrictStoredOrder_finRange {n m : ℕ} (f : Fin m ↪o Fin n) :
    simsRestrictStoredOrder f.toEmbedding (List.finRange n) = List.finRange m := by
  classical
  apply List.map_injective_iff.mpr f.toEmbedding.injective
  rw [simsRestrictStoredOrder_map]
  have hleft : ((List.finRange n).filter (fun a => decide (a ∈ Set.range f.toEmbedding))).Pairwise (· < ·) :=
    (List.pairwise_lt_finRange n).filter _
  have hright : ((List.finRange m).map f.toEmbedding).Pairwise (· < ·) :=
    (List.pairwise_lt_finRange m).map f.toEmbedding fun _ _ h => f.strictMono h
  apply hleft.eq_of_mem_iff hright
  intro a
  rw [List.mem_filter, List.mem_map]
  constructor
  · rintro ⟨_, hf⟩
    obtain ⟨b, hb⟩ := of_decide_eq_true hf
    exact ⟨b, List.mem_finRange b, hb⟩
  · rintro ⟨b, _, hb⟩
    exact ⟨List.mem_finRange a, decide_eq_true ⟨b, hb⟩⟩

end Erdos1160.Higman
