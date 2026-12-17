module

public import Erdos1160.OrderEightEncoding
import Erdos1160.CyclicPrimePowerAction
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Actions of the five groups of order eight on the cyclic group of order nine

The images of the generators are eighth roots of unity in the unit group
modulo nine. The encoded complements have one, two, or three generators.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace Erdos1160

private local instance (i : Fin 5) : Fintype (OrderEightParent i) := inferInstanceAs (Fintype (Fin 8))
private local instance (i : Fin 5) : DecidableEq (OrderEightParent i) := inferInstanceAs (DecidableEq (Fin 8))

private abbrev Nine := Multiplicative (ZMod 9)
private abbrev Signs := ({1, -1} : Set (ZMod 9))

private noncomputable def automorphismUnits : MulAut Nine ≃* (ZMod 9)ˣ := by
  have hcard : Nat.card Nine = 9 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  exact cast (congrArg (fun n => MulAut Nine ≃* (ZMod n)ˣ) hcard)
    (IsCyclic.mulAutMulEquiv Nine)

private def generatorCount (i : Fin 5) : ℕ :=
  if i = 0 then 1 else if i = 2 then 3 else 2

private def generator (i : Fin 5) (j : Fin (generatorCount i)) : OrderEightParent i :=
  if i = 0 then (1 : Fin 8)
  else if i = 2 then (⟨2 ^ (2 - j.val) % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8)
  else if j.val = 0 then (4 : Fin 8) else (1 : Fin 8)

private def generatorExponent (i : Fin 5) (x : OrderEightParent i)
    (j : Fin (generatorCount i)) : ℕ :=
  if i = 0 then x.val
  else if i = 2 then x.val / 2 ^ (2 - j.val) % 2
  else if j.val = 0 then x.val / 4 else x.val % 4

private theorem generator_word : ∀ (i : Fin 5) (x : OrderEightParent i),
    x = (List.ofFn fun j => generator i j ^ generatorExponent i x j).prod := by
  decide +kernel

private theorem eighth_roots_mod_nine : ∀ a : ZMod 9, a ^ 8 = 1 → a = 1 ∨ a = -1 := by
  decide +kernel

private noncomputable def encode (i : Fin 5)
    (φ : OrderEightParent i →* MulAut Nine) (j : Fin (generatorCount i)) : Signs := by
  let x := generator i j
  have hx : x ^ 8 = 1 := by
    apply orderOf_dvd_iff_pow_eq_one.mp
    exact (show Nat.card (OrderEightParent i) = 8 from Nat.card_fin 8) ▸ orderOf_dvd_natCard x
  have hφ : φ x ^ 8 = 1 := by rw [← map_pow, hx, map_one]
  have hu := congrArg automorphismUnits hφ
  rw [map_pow, map_one] at hu
  have hval : (automorphismUnits (φ x) : ZMod 9) ^ 8 = 1 := congrArg Units.val hu
  refine ⟨automorphismUnits (φ x), ?_⟩
  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using eighth_roots_mod_nine _ hval

private theorem encode_injective (i : Fin 5) : Function.Injective (encode i) := by
  intro f g hfg
  have hgen (j : Fin (generatorCount i)) : f (generator i j) = g (generator i j) := by
    apply automorphismUnits.injective
    exact Units.ext (congrArg Subtype.val (congrFun hfg j))
  apply MonoidHom.ext
  intro x
  conv_lhs => rw [generator_word i x]
  conv_rhs => rw [generator_word i x]
  simp only [map_list_prod, List.map_ofFn]
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext j
  change f (generator i j ^ generatorExponent i x j) = g (generator i j ^ generatorExponent i x j)
  rw [map_pow, map_pow, hgen]

private theorem card_signs : Nat.card Signs = 2 :=
  Set.ncard_pair (by decide : (1 : ZMod 9) ≠ -1)

private theorem card_actions_le (i : Fin 5) :
    Nat.card (OrderEightParent i →* MulAut Nine) ≤ 2 ^ generatorCount i := by
  have : Finite Signs := Finite.of_injective Subtype.val Subtype.val_injective
  calc
    _ ≤ Nat.card (Fin (generatorCount i) → Signs) := Nat.card_le_card_of_injective _ (encode_injective i)
    _ = _ := by rw [Nat.card_fun, Nat.card_fin, card_signs]

/-- The five groups of order eight together have at most twenty-two actions
on the cyclic group of order nine. -/
theorem sum_card_order_eight_actions_on_cyclic_nine_le :
    (∑ i : Fin 5, Nat.card (OrderEightParent i →* MulAut (Multiplicative (ZMod 9)))) ≤ 22 := by
  calc
    _ ≤ ∑ i : Fin 5, 2 ^ generatorCount i := Finset.sum_le_sum fun i _ => card_actions_le i
    _ = 22 := by decide +kernel

/-- info: 'Erdos1160.sum_card_order_eight_actions_on_cyclic_nine_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sum_card_order_eight_actions_on_cyclic_nine_le

end Erdos1160
