module

public import Erdos1160.FourFourTwoNormDigits

/-!
# The finite norm and square tables for C4 by C4 by C2
-/

@[expose] public section

namespace Erdos1160

local notation "K" => FourFourTwoKernel
local notation "W" => FourFourTwoActionParameters
local instance : Fintype K := inferInstanceAs (Fintype (ZMod 4 × ZMod 4 × ZMod 2))
local instance : DecidableEq K := inferInstanceAs (DecidableEq (ZMod 4 × ZMod 4 × ZMod 2))
local instance : Fintype W := inferInstanceAs (Fintype (Fin 6 → ZMod 2))

/-- Six-bit index of an action row. -/
def fourFourTwoRowIndex (w : W) : ℕ :=
  (w.toAdd 0).val + 2 * ((w.toAdd 1).val + 2 * ((w.toAdd 2).val +
    2 * ((w.toAdd 3).val + 2 * ((w.toAdd 4).val + 2 * (w.toAdd 5).val))))

private def lowDigit (z : K) : ℕ :=
  z.toAdd.1.val % 2 + 2 * (z.toAdd.2.1.val % 2) + 4*z.toAdd.2.2.val

def fourFourTwoSquareLookup (m : Bool) : Array ℕ :=
  if m then #[8, 8, 4, 8, 4, 8, 4, 2, 8, 8, 8, 4, 8, 4, 2, 4, 4, 4, 2, 2, 4, 4, 2, 2, 4, 4, 2, 2, 4, 4, 2, 2, 4, 4, 4, 4, 2, 2, 2, 2, 4, 4, 4, 4, 2, 2, 2, 2, 4, 2, 2, 4, 2, 4, 4, 2, 2, 4, 4, 2, 4, 2, 2, 4]
  else #[8, 8, 4, 8, 4, 8, 4, 2, 8, 8, 8, 4, 8, 4, 2, 4, 4, 4, 4, 4, 2, 2, 2, 2, 4, 4, 4, 4, 2, 2, 2, 2, 4, 4, 2, 2, 4, 4, 2, 2, 4, 4, 2, 2, 4, 4, 2, 2, 4, 2, 2, 4, 2, 4, 4, 2, 2, 4, 4, 2, 4, 2, 2, 4]

def fourFourTwoNormClass (m : Bool) : Array ℕ :=
  if m then #[4, 6, 4, 11, 4, 6, 11, 4, 8, 14, 8, 8, 11, 6, 4, 4, 5, 0, 10, 2, 5, 0, 2, 10, 12, 3, 1, 1, 9, 13, 7, 7, 7, 13, 7, 9, 10, 0, 2, 5, 1, 3, 1, 12, 2, 0, 10, 5, 10, 0, 5, 2, 7, 13, 9, 7, 1, 3, 12, 1, 2, 0, 5, 10]
  else #[4, 6, 4, 11, 4, 6, 11, 4, 8, 14, 8, 8, 11, 6, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 8, 8, 8, 8, 4, 4, 4, 4, 4, 6, 4, 4, 4, 6, 4, 4, 4, 6, 4, 4, 4, 6, 4, 4, 4, 4, 4, 11, 4, 4, 11, 4, 4, 11, 4, 4, 11, 4, 4, 4]

private def normMasks : Array ℕ := #[3, 5, 9, 15, 17, 33, 51, 65, 85, 105, 129, 153, 165, 195, 255]

def fourFourTwoPairLookup : Array ℕ := #[8, 4, 4, 8, 4, 4, 8, 4, 4, 4, 4, 4, 4, 8, 8, 4, 8, 4, 8, 4, 4, 4, 4, 8, 4, 4, 4, 8, 4, 8, 4, 4, 8, 8, 4, 4, 4, 4, 4, 8, 4, 8, 4, 4, 8, 8, 8, 8, 16, 4, 4, 8, 4, 8, 8, 4, 8, 8, 8, 16, 4, 4, 4, 4, 8, 4, 8, 4, 8, 4, 4, 8, 4, 4, 8, 4, 4, 4, 4, 4, 8, 8, 4, 4, 8, 4, 4, 8, 4, 8, 8, 4, 4, 8, 8, 8, 16, 4, 8, 8, 4, 8, 8, 8, 16, 4, 4, 4, 4, 4, 4, 4, 8, 8, 8, 4, 4, 4, 8, 8, 4, 8, 4, 8, 8, 4, 8, 8, 16, 8, 4, 8, 8, 8, 16, 4, 4, 8, 8, 4, 8, 8, 8, 8, 16, 4, 8, 8, 8, 16, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 8, 8, 8, 8, 8, 4, 4, 8, 8, 8, 4, 8, 4, 8, 8, 8, 16, 8, 8, 16, 4, 8, 4, 8, 4, 8, 8, 4, 8, 8, 8, 8, 16, 8, 16, 8, 4, 4, 8, 4, 4, 8, 8, 8, 8, 8, 8, 8, 16, 16, 8, 8, 8, 16, 8, 8, 16, 8, 16, 16, 8, 16, 16, 16, 32]

private abbrev Idx := Fin 15

private def maskClass (m : Bool) (w : W) : Idx :=
  Fin.ofNat 15 ((fourFourTwoNormClass m)[fourFourTwoRowIndex w]!)

private theorem class_eq : ∀ (m : Bool) (w : W),
    (maskClass m w).val = (fourFourTwoNormClass m)[fourFourTwoRowIndex w]! := by decide +kernel

theorem fourFourTwoSquareLookup_eq : ∀ (m : Bool) (w : W),
    fourFourTwoSquareCount m w = (fourFourTwoSquareLookup m)[fourFourTwoRowIndex w]! := by decide +kernel

private theorem mask_eq : ∀ (m : Bool) (w : W) (z : K), z * fourFourTwoMap m w z = 1 ↔
    (normMasks[(maskClass m w).val]!).testBit (lowDigit z) = true := by decide +kernel

private theorem pair_eq : ∀ a b : Idx, Fintype.card {z : K //
    (normMasks[a.val]!).testBit (lowDigit z) = true ∧ (normMasks[b.val]!).testBit (lowDigit z) = true} =
    fourFourTwoPairLookup[15 * a.val + b.val]! := by decide +kernel

theorem fourFourTwoPairLookup_eq (m : Bool) (s t : W) : fourFourTwoSwapCount m s t =
    fourFourTwoPairLookup[15 * (fourFourTwoNormClass m)[fourFourTwoRowIndex s]! +
      (fourFourTwoNormClass m)[fourFourTwoRowIndex t]!]! := by
  unfold fourFourTwoSwapCount
  calc
    _ = _ := Fintype.card_congr (Equiv.subtypeEquivRight (fun z => and_congr (mask_eq m s z) (mask_eq m t z)))
    _ = _ := by rw [pair_eq,class_eq,class_eq]

end Erdos1160

/-- info: 'Erdos1160.fourFourTwoPairLookup_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.fourFourTwoPairLookup_eq
