module

public import Erdos1160.OrderEightEncoding
public import Mathlib.GroupTheory.SemidirectProduct
import all Erdos1160.CyclicNineEightActions

/-!
# Cyclic-nine actions up to complement automorphisms

An action of an order-eight group on the cyclic group of order nine sends
each generator to the identity or inversion. The representative families
for the five complements have sizes two, three, two, three, and two.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory

namespace Erdos1160

private local instance (i : Fin 5) : Fintype (OrderEightParent i) := inferInstanceAs (Fintype (Fin 8))
private local instance (i : Fin 5) : DecidableEq (OrderEightParent i) := inferInstanceAs (DecidableEq (Fin 8))

private abbrev Code (i : Fin 5) := Fin (2 ^ generatorCount i)

private def codeBit {i : Fin 5} (b : Code i) (j : Fin (generatorCount i)) : Bool :=
  b.val.testBit j.val

private def characterBit (i : Fin 5) (b : Code i) (x : OrderEightParent i) : Bool :=
  ((List.ofFn fun j => (b.val / 2 ^ j.val % 2) * generatorExponent i x j).sum % 2) == 1

private theorem all_generator_bits : ∀ (i : Fin 5) (f : Fin (generatorCount i) → Bool),
    ∃ b : Code i, ∀ j, codeBit b j = f j := by
  decide +kernel

private theorem characterBit_generator : ∀ (i : Fin 5) (b : Code i) (j : Fin (generatorCount i)),
    characterBit i b (generator i j) = codeBit b j := by
  decide +kernel

private theorem characterBit_one : ∀ (i : Fin 5) (b : Code i), characterBit i b 1 = false := by
  decide +kernel

private theorem characterBit_mul : ∀ (i : Fin 5) (b : Code i) (x y : OrderEightParent i),
    characterBit i b (x * y) = Bool.xor (characterBit i b x) (characterBit i b y) := by
  decide +kernel

private def signUnit (b : Bool) : (ZMod 9)ˣ := if b then -1 else 1

private theorem signUnit_xor (b c : Bool) :
    signUnit (Bool.xor b c) = signUnit b * signUnit c := by
  revert b c
  decide +kernel

private noncomputable def signAction (i : Fin 5) (b : Code i) :
    OrderEightParent i →* MulAut Nine :=
  automorphismUnits.symm.toMonoidHom.comp
    { toFun := fun x => signUnit (characterBit i b x)
      map_one' := by rw [characterBit_one]; rfl
      map_mul' := by intro x y; rw [characterBit_mul, signUnit_xor] }

private theorem exists_sign_code (i : Fin 5) (φ : OrderEightParent i →* MulAut Nine) :
    ∃ b : Code i, φ = signAction i b := by
  let f (j : Fin (generatorCount i)) := decide ((encode i φ j).val = -1)
  obtain ⟨b, hb⟩ := all_generator_bits i f
  refine ⟨b, encode_injective i ?_⟩
  funext j
  apply Subtype.ext
  change (encode i φ j).val =
    (automorphismUnits (automorphismUnits.symm (signUnit (characterBit i b (generator i j)))) : ZMod 9)
  rw [MulEquiv.apply_symm_apply, characterBit_generator, hb]
  rcases (show (encode i φ j).val = 1 ∨ (encode i φ j).val = -1 from (encode i φ j).property) with h | h
  · simp [f, h, signUnit, (by decide : (1 : ZMod 9) ≠ -1)]
  · simp [f, h, signUnit]

private def orbitCount (i : Fin 5) : ℕ := ![2, 3, 2, 3, 2] i

private def representativeIndex (i : Fin 5) (b : Code i) : ℕ :=
  match i.val with
  | 0 => b.val
  | 1 => if b.val = 3 then 1 else b.val
  | 3 => min b.val 2
  | _ => min b.val 1

private theorem representativeIndex_lt : ∀ (i : Fin 5) (b : Code i),
    representativeIndex i b < orbitCount i := by
  decide +kernel

private theorem orbitCount_le : ∀ i : Fin 5, orbitCount i ≤ 2 ^ generatorCount i := by
  decide +kernel

private def orbitIndex (i : Fin 5) (b : Code i) : Fin (orbitCount i) :=
  ⟨representativeIndex i b, representativeIndex_lt i b⟩

private def representativeCode (i : Fin 5) (r : Fin (orbitCount i)) : Code i :=
  r.castLE (orbitCount_le i)

/-- Generator images for the involutions taking each sign code to its representative. -/
private def movedGenerator (i : Fin 5) (b : Code i) (j : Fin (generatorCount i)) : OrderEightParent i :=
  let get (row : Fin 3 → Fin 8) := row (Fin.ofNat 3 j.val)
  match i.val, b.val with
  | 1, 3 => get ![4, 5, 0]
  | 2, 2 => get ![2, 4, 1]
  | 2, 3 => get ![4, 6, 1]
  | 2, 4 => get ![1, 2, 4]
  | 2, 5 => get ![4, 2, 5]
  | 2, 6 => get ![1, 7, 4]
  | 2, 7 => get ![4, 5, 6]
  | 3, 3 => get ![5, 3, 0]
  | 4, 2 => get ![1, 4, 0]
  | 4, 3 => get ![6, 5, 0]
  | _, _ => generator i j

private def orbitMap (i : Fin 5) (b : Code i) (x : OrderEightParent i) : OrderEightParent i :=
  (List.ofFn fun j => movedGenerator i b j ^ generatorExponent i x j).prod

private theorem orbitMap_involutive : ∀ (i : Fin 5) (b : Code i) (x : OrderEightParent i),
    orbitMap i b (orbitMap i b x) = x := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem orbitMap_mul : ∀ (i : Fin 5) (b : Code i) (x y : OrderEightParent i),
    orbitMap i b (x * y) = orbitMap i b x * orbitMap i b y := by
  decide +kernel

private theorem orbitMap_characterBit : ∀ (i : Fin 5) (b : Code i) (x : OrderEightParent i),
    characterBit i (representativeCode i (orbitIndex i b)) (orbitMap i b x) =
      characterBit i b x := by
  decide +kernel

private def orbitEquiv (i : Fin 5) (b : Code i) : OrderEightParent i ≃* OrderEightParent i where
  toFun := orbitMap i b
  invFun := orbitMap i b
  left_inv := orbitMap_involutive i b
  right_inv := orbitMap_involutive i b
  map_mul' := orbitMap_mul i b

/-- Twelve finite groups cover the semidirect products of the cyclic group of
order nine by the five groups of order eight. -/
theorem exists_representatives_cyclic_nine_eight_actions :
    ∃ rep : Fin 12 → FiniteGrp.{0},
      ∀ (i : Fin 5) (φ : OrderEightParent i →* MulAut (Multiplicative (ZMod 9))),
        ∃ r, Nonempty (((Multiplicative (ZMod 9)) ⋊[φ] (OrderEightParent i)) ≃* rep r) := by
  let M := Σ i : Fin 5, Fin (orbitCount i)
  let e : M ≃ Fin 12 := Fintype.equivFinOfCardEq (by decide +kernel)
  let : Finite Nine := Finite.of_equiv (ZMod 9) Multiplicative.toAdd.symm
  let (i : Fin 5) (φ : OrderEightParent i →* MulAut Nine) :
      Finite (Nine ⋊[φ] (OrderEightParent i)) :=
    Finite.of_equiv (Nine × OrderEightParent i) SemidirectProduct.equivProd.symm
  let model (r : M) :=
    FiniteGrp.of (Nine ⋊[signAction r.1 (representativeCode r.1 r.2)] (OrderEightParent r.1))
  refine ⟨model ∘ e.symm, ?_⟩
  intro i φ
  obtain ⟨b, rfl⟩ := exists_sign_code i φ
  let r : M := ⟨i, orbitIndex i b⟩
  refine ⟨e r, ?_⟩
  change Nonempty (_ ≃* model (e.symm (e r)))
  rw [e.symm_apply_apply]
  refine ⟨SemidirectProduct.congr (MulEquiv.refl Nine) (orbitEquiv i b) ?_⟩
  intro x
  have h := orbitMap_characterBit i b x
  ext y
  change automorphismUnits.symm (signUnit (characterBit i b x)) y =
    automorphismUnits.symm
      (signUnit (characterBit i (representativeCode i (orbitIndex i b)) (orbitMap i b x))) y
  rw [h]

/--
info: 'Erdos1160.exists_representatives_cyclic_nine_eight_actions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_representatives_cyclic_nine_eight_actions

end Erdos1160
