module

public import Erdos1160.EightFourActionTable
import all Erdos1160.EightFourActionTable
import all Erdos1160.EightFourAutomorphisms

import Mathlib.Data.Finset.Fold

/-!
# The images of the marked elementary action rows
-/

@[expose] public section

open Finset

namespace Erdos1160

private local instance rowFintype (r : Row) : Fintype (RowDomain r) :=
  inferInstanceAs (Fintype (Fin (rowRank r) → ZMod 2))

local instance : Std.Commutative (fun x y : ℕ => x ||| y) := ⟨Nat.or_comm⟩
local instance : Std.Associative (fun x y : ℕ => x ||| y) := ⟨Nat.or_assoc⟩

private def foldBits {A : Type*} (s : Finset A) (f : A → Index) : ℕ :=
  s.fold (fun x y : ℕ => x ||| y) 0 (fun a => 2 ^ (f a).val)

private theorem foldBits_spec {A : Type*} (s : Finset A) (f : A → Index) (i : Index) :
    (foldBits s f).testBit i.val = true ↔ ∃ a ∈ s, f a = i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [foldBits]
  | @insert a s ha ih =>
    have he : foldBits (insert a s) f = 2 ^ (f a).val ||| foldBits s f := by
      unfold foldBits
      exact Finset.fold_insert ha
    rw [he, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq, ih]
    constructor
    · rintro (h | h)
      · exact ⟨a, Finset.mem_insert_self _ _, Fin.ext h⟩
      · obtain ⟨b, hb, hbi⟩ := h
        exact ⟨b, Finset.mem_insert_of_mem hb, hbi⟩
    · rintro ⟨b, hb, hbi⟩
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact Or.inl (congrArg Fin.val hbi)
      · exact Or.inr ⟨b, hb, hbi⟩

set_option maxRecDepth 131072 in
set_option maxHeartbeats 10000000 in
private theorem rowValue_mask : ∀ r : Row,
    foldBits (Finset.univ : Finset (RowDomain r)) (rowValue r) = rowMask r := by
  apply forall_rows_of_blocks
  intro i
  fin_cases i <;> decide +kernel

private theorem mem_rowIndices_iff (r : Row) (i : Index) :
    i ∈ rowIndices r ↔ ∃ v, rowValue r v = i := by
  simp only [rowIndices, Finset.mem_filter, Finset.mem_univ, true_and,
    ← rowValue_mask r, foldBits_spec]

set_option maxHeartbeats 10000000 in
private theorem rowIndices_card : ∀ r : Row, (rowIndices r).card = 2 ^ rowRank r := by
  apply forall_rows_of_blocks
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 8192 in
private theorem rowValue_injective (r : Row) : Function.Injective (rowValue r) := by
  let f (v : RowDomain r) : rowIndices r := ⟨rowValue r v, (mem_rowIndices_iff r _).mpr ⟨v, rfl⟩⟩
  have hf : Function.Surjective f := by
    intro a
    obtain ⟨v, hv⟩ := (mem_rowIndices_iff r a.val).mp a.property
    refine ⟨v, ?_⟩
    apply Subtype.ext
    exact hv
  have hcard : Fintype.card (RowDomain r) = Fintype.card (rowIndices r) := by
    change Fintype.card (Fin (rowRank r) → ZMod 2) = _
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card, Fintype.card_coe, rowIndices_card]
  have hinj := ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hf, hcard⟩).1
  intro v w h
  apply hinj
  apply Subtype.ext
  exact h

end Erdos1160
