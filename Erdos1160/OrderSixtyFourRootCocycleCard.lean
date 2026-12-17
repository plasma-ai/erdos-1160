module

public import Erdos1160.OrderOneHundredTwentyEightPrefixCertificate

import all Erdos1160.CentralTwoLabeledColumns
import all Erdos1160.OrderOneHundredTwentyEightFastCertificate

/-!
# Normalized cocycle counts on order-sixty-four quotient roots

The checked pivot rows bound the cardinality of the normalized cocycle
space. This quantity can also control further central extensions.
-/

@[expose] public section

namespace Erdos1160

open BinaryEchelon

private theorem labeled_normalized_cocycle_card_le {n d s : ℕ}
    (w : CentralTwoLabeledColumns n d s) (mul : Fin n → Fin n → Fin n) (one : Fin n)
    {Q : Type} [Group Q] [Finite Q] (e : Q ≃ Fin n)
    (hmul : ∀ a b, e (a * b) = mul (e a) (e b)) (hone : e 1 = one)
    (hw : w.ValidWords mul one) (hs : w.ValidSlots mul)
    (triple : ℕ → Fin n × Fin n × Fin d) (free : List (Fin s))
    (steps : List (Step s))
    (hrows : checkRows (w.equation mul one triple) #[] steps = true)
    (hcols : checkColumns ⟨free.map fun j => (j, 0), #[]⟩ steps = true) :
    let words := w.generatorWords mul one e hmul hone hw
    Nat.card {f : Q → Q → ZMod 2 // IsCentralTwoCocycle f ∧ words.ColumnsNormalized f}
      ≤ 2 ^ free.length := by
  let words := w.generatorWords mul one e hmul hone hw
  let index (q : Q) (j : Fin d) := w.columnIndex (e q) j
  let slots (j : Fin s) : Q × Fin d := (e.symm (w.slot j).1, (w.slot j).2)
  let tuple (r : ℕ) : Q × Q × Fin d :=
    (e.symm (triple r).1, e.symm (triple r).2.1, (triple r).2.2)
  have hvalid : words.ValidColumnSlots index slots := by
    intro a i
    have hs' := hs (e a) i
    change match w.columnIndex (e a) i with
      | none => words.word (a * words.generator i) = words.word a ++ [i]
      | some j => slots j = (a, i)
    cases h : w.columnIndex (e a) i with
    | none =>
        simpa only [index, h, words, CentralTwoLabeledColumns.generatorWords,
          hmul, e.apply_symm_apply] using hs'
    | some j =>
        have hj : w.slot j = (e a, i) := by simpa only [h] using hs'
        change slots j = (a, i)
        simp only [slots, hj, e.symm_apply_apply]
  apply words.card_normalized_cocycle_le_of_pivot_rows index slots hvalid tuple free steps ?_ hcols
  simpa only [words, index, tuple, CentralTwoLabeledColumns.packed_equation_eq] using hrows

namespace Order128RootChart

/-- Extract the normalized cocycle cardinality from a checked prefix-product certificate. -/
theorem normalized_cocycle_card_le_of_prefix_products (c : Order128RootChart)
    (step : Fin 64 → Fin c.rank → Fin 64) (hc : c.ValidWithPrefixProducts step)
    (hf : IsCentralTwoCocycle (order64DecodedCocycle c.parentIndex c.parentRoot)) :
    ∃ words : CentralTwoGeneratorWords
        (centralTwoModel (order64DecodedCocycle c.parentIndex c.parentRoot) hf) (Fin c.rank),
      Nat.card {f // IsCentralTwoCocycle f ∧ words.ColumnsNormalized f} ≤ 2 ^ c.freeCount := by
  let Q := centralTwoModel (order64DecodedCocycle c.parentIndex c.parentRoot) hf
  let e : Q ≃ Fin 64 := order64RootLabels c.parentIndex
  obtain ⟨hstep, hwords, hslots, hrows, hcols⟩ := hc
  have hfast := c.wordMul_eq step hstep hwords hf
  have hm (a b : Q) : e (a * b) = c.wordMul step (e a) (e b) := by
    rw [hfast]
    change e (a * b) = e (centralTwoProduct (order64RootCocycle c.parentIndex c.parentRoot)
      (e.symm (e a)) (e.symm (e b)))
    rw [e.symm_apply_apply, e.symm_apply_apply, order64RootCocycle_eq]
    rfl
  have hone : e 1 = 0 := rfl
  have hunit (a : Fin 64) : c.wordMul step a 0 = a := by
    obtain ⟨x, rfl⟩ := e.surjective a
    rw [← hone, ← hm, mul_one]
  have hassoc (a b t : Fin 64) :
      c.wordMul step (c.wordMul step a b) t = c.wordMul step a (c.wordMul step b t) := by
    obtain ⟨x, rfl⟩ := e.surjective a
    obtain ⟨y, rfl⟩ := e.surjective b
    obtain ⟨z, rfl⟩ := e.surjective t
    rw [← hm, ← hm, ← hm, ← hm, mul_assoc]
  have hprod (a : Fin 64) (i : Fin c.rank) :
      step a i = c.wordMul step a (c.labeledColumns.generator i) := by
    rw [hfast]
    exact hstep a i
  rw [c.labeledColumns.equationRight_eq (c.wordMul step) 0 step hprod hassoc hunit] at hrows
  have hw : c.labeledColumns.ValidWords (c.wordMul step) 0 := hfast.symm ▸ hwords
  refine ⟨c.labeledColumns.generatorWords _ 0 e hm hone hw, ?_⟩
  simpa only [c.free_length] using labeled_normalized_cocycle_card_le c.labeledColumns
    (c.wordMul step) 0 e hm hone hw hslots c.equationTriple c.free c.steps hrows hcols

end Order128RootChart
end Erdos1160

/-- info: 'Erdos1160.Order128RootChart.normalized_cocycle_card_le_of_prefix_products' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Order128RootChart.normalized_cocycle_card_le_of_prefix_products
