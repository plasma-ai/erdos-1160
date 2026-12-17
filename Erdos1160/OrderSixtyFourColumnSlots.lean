module

public import Erdos1160.OrderSixtyFourColumns

import Mathlib.Tactic.FinCases

/-!
# Slot checks for the order-sixty-four charts

The lookup distinguishes tree zeros from actual packed coordinates.
-/

@[expose] public section

namespace Erdos1160

private def order64TableMul (i : Fin 90) : Fin 32 → Fin 32 → Fin 32 :=
  let c := orderThirtyTwoRankChart (order64ParentIndex i)
  orderThirtyTwoTableMul c.parent c.assignment

private def order64TableSlotCheck (i : Fin 90) (a : Fin 32) (g : OrderSixtyFourGenerators i) : Bool :=
  let c := orderThirtyTwoRankChart (order64ParentIndex i)
  let d : Fin c.rank := g
  match order64TableColumnIndex i a g with
  | none => c.words (order64TableMul i a (c.generators d)) == (c.words a ++ [d])
  | some j => (order64CocycleChart i).slots[j.val]'j.isLt == (a, g.val)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem order64_table_index_valid (i : Fin 90) :
    ∀ (a : Fin 32) (g : OrderSixtyFourGenerators i), order64TableSlotCheck i a g = true := by
  fin_cases i <;> decide +kernel

/-- The computed slot lookup agrees with the normalized word tree and the slot list. -/
theorem order64_valid_slots (i : Fin 90) :
    (order64GeneratorWords i).ValidColumnSlots (order64ColumnIndex i) (order64SlotAt i) := by
  intro a g
  let e := order64ParentEquiv i
  let c := orderThirtyTwoRankChart (order64ParentIndex i)
  let d : Fin c.rank := g
  have h := order64_table_index_valid i (e a) g
  unfold order64TableSlotCheck at h
  simp only [order64ColumnIndex]
  cases hidx : order64TableColumnIndex i (order64ParentEquiv i a) g with
  | none =>
      rw [hidx] at h
      change c.words (e (a * e.symm (c.generators d))) = c.words (e a) ++ [d]
      have hm : order64TableMul i (e a) (c.generators d) = e (a * e.symm (c.generators d)) := by
        change e (e.symm (e a) * e.symm (c.generators d)) = _
        rw [e.symm_apply_apply]
      exact hm ▸ (beq_iff_eq.mp h)
  | some j =>
      rw [hidx] at h
      have hslot := beq_iff_eq.mp h
      let : NeZero (order64ChartRank i) := ⟨Nat.ne_of_gt (order64_generator_count_pos i)⟩
      change (e.symm ((order64CocycleChart i).slots[j.val]'j.isLt).1,
        Fin.ofNat (order64ChartRank i) ((order64CocycleChart i).slots[j.val]'j.isLt).2) = (a, g)
      rw [hslot, e.symm_apply_apply]
      congr 1
      exact Fin.ext (Nat.mod_eq_of_lt g.isLt)

end Erdos1160
