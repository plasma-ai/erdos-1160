module

public import Erdos1160.OrderOneHundredTwentyEightRootCertificates

/-!
# Checking pivot rows with certified generator products

Only right multiplication by the stored generators is compared with the
order-64 root multiplication. The checked words then give every product.
-/

@[expose] public section

open Erdos1160.BinaryEchelon

namespace Erdos1160.Order128RootChart

/-- Multiply numbered elements by following the listed word of the right factor. -/
def wordMul (c : Order128RootChart) (step : Fin 64 → Fin c.rank → Fin 64) (a b : Fin 64) : Fin 64 :=
  (c.word b).foldl step a

/-- The checks for using a separate right-generator table during elimination. -/
def ValidWithGeneratorProducts (c : Order128RootChart) (step : Fin 64 → Fin c.rank → Fin 64) : Prop :=
  let mul := order64RootTable c.parentIndex c.parentRoot
  (∀ a i, step a i = mul a (c.generator i)) ∧
    c.labeledColumns.ValidWords mul 0 ∧ c.labeledColumns.ValidSlots (c.wordMul step) ∧
    checkRows (c.labeledColumns.equation (c.wordMul step) 0 c.equationTriple) #[] c.steps = true ∧
    checkColumns ⟨c.free.map fun j => (j, 0), #[]⟩ c.steps = true

instance (c : Order128RootChart) (step : Fin 64 → Fin c.rank → Fin 64) :
    Decidable (c.ValidWithGeneratorProducts step) := by
  unfold ValidWithGeneratorProducts
  infer_instance

private theorem wordMul_eq (c : Order128RootChart) (step : Fin 64 → Fin c.rank → Fin 64)
    (hs : ∀ a i, step a i = order64RootTable c.parentIndex c.parentRoot a (c.generator i))
    (hw : c.labeledColumns.ValidWords (order64RootTable c.parentIndex c.parentRoot) 0)
    (hf : IsCentralTwoCocycle (order64DecodedCocycle c.parentIndex c.parentRoot)) :
    c.wordMul step = order64RootTable c.parentIndex c.parentRoot := by
  let Q := centralTwoModel (order64DecodedCocycle c.parentIndex c.parentRoot) hf
  let e : Q ≃ Fin 64 := order64RootLabels c.parentIndex
  have hm (a b : Q) : e (a * b) = order64RootTable c.parentIndex c.parentRoot (e a) (e b) := by
    change e (a * b) = e (centralTwoProduct (order64RootCocycle c.parentIndex c.parentRoot)
      (e.symm (e a)) (e.symm (e b)))
    rw [e.symm_apply_apply, e.symm_apply_apply, order64RootCocycle_eq]
    rfl
  have hone : e 1 = 0 := rfl
  let word := c.labeledColumns.generatorWords _ 0 e hm hone hw
  have hword (a : Q) (js : List (Fin c.rank)) :
      js.foldl step (e a) = e (a * (js.map word.generator).prod) := by
    induction js generalizing a with
    | nil => simp
    | cons j js ih =>
        have hgen : e (word.generator j) = c.generator j := by
          change e (e.symm (c.generator j)) = c.generator j
          exact e.apply_symm_apply _
        rw [List.foldl_cons, hs, ← hgen, ← hm, ih, List.map_cons, List.prod_cons, mul_assoc]
  funext a b
  change (c.word b).foldl step a = _
  have he : (word.word (e.symm b)) = c.word b := by
    change c.word (e (e.symm b)) = c.word b
    rw [e.apply_symm_apply]
  rw [← he, ← e.apply_symm_apply a, hword, word.prod_word, hm, e.apply_symm_apply, e.apply_symm_apply]

/-- The checked generator products give the same bound as the full multiplication table. -/
theorem extension_count_le_of_generator_products (c : Order128RootChart)
    (step : Fin 64 → Fin c.rank → Fin 64) (hc : c.ValidWithGeneratorProducts step)
    (hf : IsCentralTwoCocycle (order64DecodedCocycle c.parentIndex c.parentRoot)) :
    gWith (ExtensionOfKernelOrder 2 (centralTwoModel (order64DecodedCocycle c.parentIndex c.parentRoot) hf))
      128 ≤ 2 ^ c.freeCount := by
  obtain ⟨hstep, hwords, hslots, hrows, hcols⟩ := hc
  have hm := c.wordMul_eq step hstep hwords hf
  rw [hm] at hslots hrows
  exact c.extension_count_le ⟨hwords, hslots, hrows, hcols⟩ hf

/-- info: 'Erdos1160.Order128RootChart.extension_count_le_of_generator_products' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms extension_count_le_of_generator_products

end Erdos1160.Order128RootChart
