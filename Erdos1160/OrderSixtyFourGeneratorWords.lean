module

public import Erdos1160.CentralTwoGeneratorColumns
public import Erdos1160.OrderThirtyTwoRankCover
public import Erdos1160.OrderSixtyFourCocycleData

import Mathlib.Tactic.FinCases

/-!
# Generator words for the order-sixty-four quotient charts

A word and its prefix are checked in the existing order-thirty-two model.
The prefix gives the predecessor needed for the tree normalization.
-/

@[expose] public section

namespace Erdos1160

/-- The order-thirty-two quotient at a selected order-sixty-four chart. -/
abbrev OrderSixtyFourParent (i : Fin 90) := OrderThirtyTwoRankModel (order64CocycleChart i).parentIndex

/-- The generator indices of the selected quotient. -/
abbrev OrderSixtyFourGenerators (i : Fin 90) := Fin (orderThirtyTwoRankChart (order64CocycleChart i).parentIndex).rank

/-- The table numbering of an order-thirty-two quotient at a selected chart. -/
def order64ParentEquiv (i : Fin 90) : OrderSixtyFourParent i ≃ Fin 32 :=
  orderThirtyTwoRankEquiv (order64CocycleChart i).parentIndex

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
/-- Verify the words and their prefixes against the numbered quotient tables. -/
theorem order_thirty_two_word_check (j : Fin 95) :
    (orderThirtyTwoRankChart j).words 0 = [] ∧
      (∀ i : Fin (orderThirtyTwoRankChart j).rank,
        (orderThirtyTwoRankChart j).words ((orderThirtyTwoRankChart j).generators i) = [i]) ∧
      (∀ a : Fin 32,
        orderThirtyTwoRankWords j
          ((((orderThirtyTwoRankChart j).words a).dropLast.map (orderThirtyTwoRankGenerators j)).prod) =
            ((orderThirtyTwoRankChart j).words a).dropLast) := by
  fin_cases j <;> decide +kernel

/-- The checked generator words used to normalize the factor set of an extension. -/
def order64GeneratorWords (i : Fin 90) :
    CentralTwoGeneratorWords (OrderSixtyFourParent i) (OrderSixtyFourGenerators i) := by
  let j := (order64CocycleChart i).parentIndex
  let e := orderThirtyTwoRankEquiv j
  let g := orderThirtyTwoRankGenerators j
  let word := orderThirtyTwoRankWords j
  have h := order_thirty_two_word_check j
  refine ⟨g, word, ?_, ?_, ?_, ?_⟩
  · change (orderThirtyTwoRankChart j).words (e 1) = []
    have h1 : e 1 = 0 := orderThirtyTwoTableEquiv_one _ _
    simpa only [h1] using h.1
  · intro d
    change (orderThirtyTwoRankChart j).words (e (e.symm ((orderThirtyTwoRankChart j).generators d))) = [d]
    rw [e.apply_symm_apply]
    exact h.2.1 d
  · intro a
    exact orderThirtyTwoRankWords_prod j a
  · intro a ha
    have hprod : ((word a).map g).prod = a := orderThirtyTwoRankWords_prod j a
    have hne : word a ≠ [] := by
      intro he
      exact ha (by simpa [he] using hprod.symm)
    let p := ((word a).dropLast.map g).prod
    let d := (word a).getLast hne
    have hp : word p = (word a).dropLast := h.2.2 (e a)
    have hw : (word a).dropLast ++ [d] = word a := List.dropLast_concat_getLast hne
    refine ⟨p, d, ?_, hw.symm.trans (congrArg (· ++ [d]) hp.symm)⟩
    calc
      a = ((word a).map g).prod := hprod.symm
      _ = p * g d := by rw [← hw, List.map_append, List.prod_append]; simp [p]

/-- The quotient charts use at least one generator. -/
theorem order64_generator_count_pos (i : Fin 90) :
    0 < (orderThirtyTwoRankChart (order64CocycleChart i).parentIndex).rank := by
  have h : ∀ j : Fin 95, 0 < (orderThirtyTwoRankChart j).rank := by decide +kernel
  exact h (order64CocycleChart i).parentIndex

end Erdos1160
