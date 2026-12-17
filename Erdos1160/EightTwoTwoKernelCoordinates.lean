module

public import Erdos1160.RankFiveEightTwoTwoProfileMarking
import Mathlib.Tactic.FinCases

/-!
# Packed coordinates for the mixed abelian Frattini kernel
-/

@[expose] public section

open CategoryTheory GroupExtension Finset

namespace Erdos1160

local notation "N" => EightTwoTwoKernel

local instance : Fintype N := inferInstanceAs (Fintype (ZMod 8 × MixedSixteenPlane))
local instance : DecidableEq N := inferInstanceAs (DecidableEq (ZMod 8 × MixedSixteenPlane))

private def unpackKernel (x : Fin 32) : N :=
  Multiplicative.ofAdd (((x.val % 8 : ℕ) : ZMod 8),
    fun i => ((x.val / (8 * 2 ^ i.val) % 2 : ℕ) : ZMod 2))

private theorem squareKey_lt (x : N) : eightTwoTwoSquareKey x < 32 := by
  have ha := ZMod.val_lt x.toAdd.1
  have hb := ZMod.val_lt (x.toAdd.2 0)
  have hc := ZMod.val_lt (x.toAdd.2 1)
  unfold eightTwoTwoSquareKey
  omega

private def packKernel (x : N) : Fin 32 := ⟨eightTwoTwoSquareKey x, squareKey_lt x⟩

private def kernelCoordinates : N ≃ Fin 32 where
  toFun := packKernel
  invFun := unpackKernel
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private theorem squareKey_injective : Function.Injective eightTwoTwoSquareKey :=
  fun _ _ h => kernelCoordinates.injective (Fin.ext h)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem squareKey_mul : ∀ x y : N,
    eightTwoTwoSquareKey (x * y) =
      eightTwoTwoPackedKernelAdd (eightTwoTwoSquareKey x) (eightTwoTwoSquareKey y) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem topActionKey : ∀ (a : Fin 16) (x : N),
    eightTwoTwoSquareKey (eightTwoTwoTopMap a x) =
      eightTwoTwoPackedKernelAction false a.val (eightTwoTwoSquareKey x) := by
  intro a
  fin_cases a <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem shearActionKey : ∀ (a : Fin 32) (x : N),
    eightTwoTwoSquareKey (eightTwoTwoShearMap a x) =
      eightTwoTwoPackedKernelAction true a.val (eightTwoTwoSquareKey x) := by
  intro a
  fin_cases a <;> decide +kernel

private theorem packedAdd_comm (x y : ℕ) :
    eightTwoTwoPackedKernelAdd x y = eightTwoTwoPackedKernelAdd y x := by
  simp only [eightTwoTwoPackedKernelAdd, Nat.add_comm x y, Nat.xor_comm x y]

end Erdos1160
