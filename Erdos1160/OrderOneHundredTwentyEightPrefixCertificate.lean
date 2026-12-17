module

public import Erdos1160.CentralTwoRightGeneratorWalk
public import Erdos1160.OrderOneHundredTwentyEightFastCertificate
import all Erdos1160.OrderOneHundredTwentyEightFastCertificate

/-!
# Single-prefix word checks for the order-128 certificates
-/

@[expose] public section

open Erdos1160.BinaryEchelon

namespace Erdos1160.Order128RootChart

/-- Validate a certificate while evaluating each word with a single product prefix. -/
def ValidWithPrefixProducts (c : Order128RootChart) (step : Fin 64 → Fin c.rank → Fin 64) : Prop :=
  let mul := order64RootTable c.parentIndex c.parentRoot
  (∀ a i, step a i = mul a (c.generator i)) ∧
    c.labeledColumns.ValidWords mul 0 ∧ c.labeledColumns.ValidSlots (c.wordMul step) ∧
    checkRows (c.labeledColumns.equationRight (c.wordMul step) step c.equationTriple) #[] c.steps = true ∧
    checkColumns ⟨c.free.map fun j => (j, 0), #[]⟩ c.steps = true

instance (c : Order128RootChart) (step : Fin 64 → Fin c.rank → Fin 64) :
    Decidable (c.ValidWithPrefixProducts step) := by
  unfold ValidWithPrefixProducts
  infer_instance

/-- The single-prefix checker certifies the same extension count. -/
theorem extension_count_le_of_prefix_products (c : Order128RootChart)
    (step : Fin 64 → Fin c.rank → Fin 64) (hc : c.ValidWithPrefixProducts step)
    (hf : IsCentralTwoCocycle (order64DecodedCocycle c.parentIndex c.parentRoot)) :
    gWith (ExtensionOfKernelOrder 2 (centralTwoModel (order64DecodedCocycle c.parentIndex c.parentRoot) hf))
      128 ≤ 2 ^ c.freeCount := by
  obtain ⟨hstep, hwords, hslots, hrows, hcols⟩ := hc
  have hfast := c.wordMul_eq step hstep hwords hf
  let Q := centralTwoModel (order64DecodedCocycle c.parentIndex c.parentRoot) hf
  let e : Q ≃ Fin 64 := order64RootLabels c.parentIndex
  have hm (a b : Q) : e (a * b) = c.wordMul step (e a) (e b) := by
    rw [hfast]
    change e (a * b) = e (centralTwoProduct (order64RootCocycle c.parentIndex c.parentRoot)
      (e.symm (e a)) (e.symm (e b)))
    rw [e.symm_apply_apply, e.symm_apply_apply, order64RootCocycle_eq]
    rfl
  have hone : e 1 = 0 := rfl
  have hunit : ∀ a, c.wordMul step a 0 = a := by
    intro a
    obtain ⟨x, rfl⟩ := e.surjective a
    rw [← hone, ← hm, mul_one]
  have hassoc : ∀ a b t,
      c.wordMul step (c.wordMul step a b) t = c.wordMul step a (c.wordMul step b t) := by
    intro a b t
    obtain ⟨x, rfl⟩ := e.surjective a
    obtain ⟨y, rfl⟩ := e.surjective b
    obtain ⟨z, rfl⟩ := e.surjective t
    rw [← hm, ← hm, ← hm, ← hm, mul_assoc]
  have hprod (a : Fin 64) (i : Fin c.rank) :
      step a i = c.wordMul step a (c.labeledColumns.generator i) := by
    rw [hfast]
    exact hstep a i
  rw [c.labeledColumns.equationRight_eq (c.wordMul step) 0 step hprod hassoc hunit] at hrows
  exact c.extension_count_le_of_generator_products step ⟨hstep, hwords, hslots, hrows, hcols⟩ hf

/-- info: 'Erdos1160.Order128RootChart.extension_count_le_of_prefix_products' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms extension_count_le_of_prefix_products

end Erdos1160.Order128RootChart
