module

public import Erdos1160.OrderThirtyTwoRankCover
public import Mathlib.GroupTheory.Subgroup.Center

import Mathlib.Tactic.FinCases

/-!
# Centers of the ranked order-thirty-two charts

An element commutes with the whole group exactly when it commutes with
the stored generators. The center sizes are checked on those generators.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

private def centerCodes (j : Fin 95) : Finset (Fin 32) :=
  let e := orderThirtyTwoRankEquiv j
  let g := orderThirtyTwoRankGenerators j
  Finset.univ.filter fun a =>
    ∀ i, e (g i * e.symm a) = e (e.symm a * g i)

private def centerSizes : Array ℕ := #[
  32, 32, 8, 8, 8, 32, 32, 32, 32, 8, 8, 8, 32, 32, 8, 8, 8, 8, 8,
  8, 8, 8, 8, 4, 4, 8, 8, 4, 8, 4, 4, 2, 4, 8, 8, 2, 2, 32,
  32, 8, 8, 32, 8, 8, 2, 2, 32, 8, 8, 4, 4, 4, 2, 4, 2, 4, 8,
  4, 4, 8, 8, 4, 4, 4, 4, 4, 8, 4, 4, 4, 8, 4, 4, 8, 4, 8,
  8, 4, 8, 4, 4, 8, 4, 4, 4, 4, 4, 2, 4, 2, 2, 4, 4, 4, 4
]

/-- The checked center size indexed by the ranked chart. -/
@[no_expose] def orderThirtyTwoRankCenterSize (j : Fin 95) : ℕ := centerSizes[j.val]!

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem centerCodes_card (j : Fin 95) :
    (centerCodes j).card = orderThirtyTwoRankCenterSize j := by
  fin_cases j <;> decide +kernel

private theorem mem_center_iff_centerCodes (j : Fin 95) (a : OrderThirtyTwoRankModel j) :
    a ∈ Subgroup.center (OrderThirtyTwoRankModel j) ↔ orderThirtyTwoRankEquiv j a ∈ centerCodes j := by
  let e := orderThirtyTwoRankEquiv j
  let g := orderThirtyTwoRankGenerators j
  change a ∈ Subgroup.center (OrderThirtyTwoRankModel j) ↔ e a ∈ centerCodes j
  simp only [centerCodes, Finset.mem_filter, Finset.mem_univ, true_and]
  change a ∈ Subgroup.center (OrderThirtyTwoRankModel j) ↔
    ∀ i, e (g i * e.symm (e a)) = e (e.symm (e a) * g i)
  rw [e.symm_apply_apply]
  constructor
  · intro ha i
    exact congrArg e (Subgroup.mem_center_iff.mp ha (g i))
  · intro h
    apply Subgroup.mem_center_iff.mpr
    intro b
    rw [← orderThirtyTwoRankWords_prod j b]
    exact Commute.list_prod_left _ a (by
      intro x hx
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      exact e.injective (h i))

/-- The finite generator test computes the whole center cardinality. -/
theorem card_center_orderThirtyTwoRankModel (j : Fin 95) :
    Nat.card (Subgroup.center (OrderThirtyTwoRankModel j)) = orderThirtyTwoRankCenterSize j := by
  let e : Subgroup.center (OrderThirtyTwoRankModel j) ≃ ↥(centerCodes j) :=
    Equiv.subtypeEquiv (orderThirtyTwoRankEquiv j) (mem_center_iff_centerCodes j)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, centerCodes_card]

end Erdos1160
