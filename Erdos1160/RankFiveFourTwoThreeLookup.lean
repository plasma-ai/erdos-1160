module

public import Erdos1160.RankFiveFourTwoThreeNormBudget
import all Erdos1160.FourFourTwoEchelonBudget

/-!
# Norm and passive fixed-point counts in the five-bit kernel
-/

@[expose] public section

namespace Erdos1160.FourTwoThree

local notation "N" => InversionFourTwoThreeKernel
local notation "W" => FourFourTwoActionParameters
local instance : Fintype N := inferInstanceAs (Fintype (ZMod 4 × (Fin 3 → ZMod 2)))
local instance : DecidableEq N := inferInstanceAs (DecidableEq (ZMod 4 × (Fin 3 → ZMod 2)))
local instance : Fintype W := inferInstanceAs (Fintype (Fin 6 → ZMod 2))

def squareLookup (b : Bool) : Array ℕ :=
  if b then #[16, 16, 8, 8, 8, 8, 8, 8, 8, 8, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 2, 2, 2, 2, 4, 4, 4, 4, 2, 2, 2, 2, 4, 4, 2, 2, 4, 4, 2, 2, 4, 4, 2, 2, 4, 4, 2, 2, 4, 4, 2, 2, 2, 2, 4, 4, 4, 4, 2, 2, 2, 2, 4, 4]
  else #[16, 16, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 16, 16, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 16, 16, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 16, 16, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8]

def fixedLookup (b : Bool) : Array ℕ :=
  if b then #[16, 16, 8, 8, 8, 8, 8, 8, 16, 16, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 4, 4, 4, 4, 8, 8, 8, 8, 4, 4, 4, 4, 8, 8, 4, 4, 8, 8, 4, 4, 8, 8, 4, 4, 8, 8, 4, 4, 8, 8, 4, 4, 4, 4, 8, 8, 8, 8, 4, 4, 4, 4, 8, 8]
  else #[16, 16, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 16, 16, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 16, 16, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 16, 16, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8]

def normClass (b : Bool) : Array ℕ :=
  if b then #[10, 22, 17, 6, 18, 3, 11, 21, 10, 10, 4, 4, 1, 1, 9, 9, 4, 6, 4, 6, 5, 0, 5, 0, 4, 17, 17, 4, 16, 2, 2, 16, 1, 3, 2, 0, 1, 3, 2, 0, 1, 18, 16, 5, 18, 1, 5, 16, 9, 21, 16, 0, 16, 0, 9, 21, 9, 11, 2, 5, 5, 2, 11, 9]
  else #[10, 22, 15, 7, 17, 6, 13, 19, 18, 3, 12, 20, 11, 21, 14, 8, 10, 22, 15, 7, 17, 6, 13, 19, 18, 3, 12, 20, 11, 21, 14, 8, 10, 22, 15, 7, 17, 6, 13, 19, 18, 3, 12, 20, 11, 21, 14, 8, 10, 22, 15, 7, 17, 6, 13, 19, 18, 3, 12, 20, 11, 21, 14, 8]

private def normMasks : Array ℕ := #[15, 85, 165, 255, 1285, 2565, 3855, 13107, 15555, 20485, 21845, 23205, 26265, 26985, 38505, 39321, 40965, 42405, 43605, 50115, 52275, 61455, 65535]

def pairLookup : Array ℕ := #[8, 4, 4, 8, 4, 4, 8, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 8, 8, 4, 8, 4, 8, 4, 4, 4, 4, 4, 4, 8, 4, 4, 4, 4, 4, 4, 4, 8, 4, 4, 4, 8, 4, 4, 8, 8, 4, 4, 4, 4, 4, 4, 4, 8, 4, 4, 4, 4, 4, 8, 4, 4, 4, 4, 8, 8, 8, 8, 16, 4, 4, 8, 8, 8, 4, 8, 8, 8, 8, 8, 8, 4, 8, 8, 8, 8, 8, 16, 4, 4, 4, 4, 8, 4, 8, 4, 4, 4, 8, 4, 4, 4, 4, 4, 4, 8, 4, 4, 4, 4, 8, 4, 4, 4, 4, 4, 8, 8, 4, 4, 4, 4, 8, 4, 4, 4, 4, 4, 4, 8, 4, 4, 4, 8, 8, 4, 4, 8, 8, 8, 16, 8, 8, 4, 8, 8, 8, 8, 8, 8, 4, 8, 8, 8, 8, 8, 16, 4, 4, 4, 8, 4, 4, 8, 16, 8, 4, 8, 8, 8, 8, 8, 8, 4, 8, 8, 8, 8, 8, 16, 4, 4, 4, 8, 4, 4, 8, 8, 16, 4, 8, 8, 8, 8, 8, 8, 4, 8, 8, 8, 8, 8, 16, 4, 4, 4, 4, 4, 4, 4, 4, 4, 8, 8, 8, 4, 4, 4, 4, 4, 4, 4, 4, 4, 8, 8, 4, 8, 4, 8, 8, 4, 8, 8, 8, 8, 16, 8, 8, 8, 8, 8, 4, 8, 8, 8, 8, 8, 16, 4, 4, 8, 8, 4, 8, 8, 8, 8, 8, 8, 16, 8, 8, 8, 8, 4, 8, 8, 8, 8, 8, 16, 4, 4, 4, 8, 4, 4, 8, 8, 8, 4, 8, 8, 16, 8, 8, 8, 4, 8, 8, 8, 8, 8, 16, 4, 4, 4, 8, 4, 4, 8, 8, 8, 4, 8, 8, 8, 16, 8, 8, 4, 8, 8, 8, 8, 8, 16, 4, 4, 4, 8, 4, 4, 8, 8, 8, 4, 8, 8, 8, 8, 16, 8, 4, 8, 8, 8, 8, 8, 16, 4, 4, 4, 8, 4, 4, 8, 8, 8, 4, 8, 8, 8, 8, 8, 16, 4, 8, 8, 8, 8, 8, 16, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 8, 8, 8, 4, 4, 8, 8, 4, 4, 8, 8, 8, 4, 8, 8, 8, 4, 8, 8, 8, 8, 8, 8, 8, 16, 8, 8, 8, 8, 16, 4, 8, 4, 8, 4, 8, 8, 8, 8, 4, 8, 8, 8, 8, 8, 8, 8, 8, 16, 8, 8, 8, 16, 4, 4, 4, 8, 4, 4, 8, 8, 8, 4, 8, 8, 8, 8, 8, 8, 4, 8, 8, 16, 8, 8, 16, 4, 4, 4, 8, 4, 4, 8, 8, 8, 4, 8, 8, 8, 8, 8, 8, 4, 8, 8, 8, 16, 8, 16, 8, 4, 4, 8, 4, 4, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 16, 16, 8, 8, 8, 16, 8, 8, 16, 16, 16, 8, 16, 16, 16, 16, 16, 16, 8, 16, 16, 16, 16, 16, 32]

abbrev classCount : ℕ := 23

private def lowDigit (z : N) : ℕ :=
  z.toAdd.1.val % 2 + 2 * ((z.toAdd.2 0).val + 2 * ((z.toAdd.2 1).val + 2 * (z.toAdd.2 2).val))

private def maskClass (b : Bool) (s : W) : Fin classCount :=
  Fin.ofNat classCount ((normClass b)[fourFourTwoRowIndex s]!)

private theorem class_eq : ∀ (b : Bool) (w : W),
    (maskClass b w).val = (normClass b)[fourFourTwoRowIndex w]! := by decide +kernel

theorem squareLookup_eq (b : Bool) (w : W) :
    squareCount b w = (squareLookup b)[fourFourTwoRowIndex w]! := by
  have h (v : Fin 64) : ∀ b : Bool, squareCount b (unpack v) = (squareLookup b)[v.val]! := by
    fin_cases v <;> decide +kernel
  simpa only [unpack_read] using h ⟨fourFourTwoRowIndex w,read_lt _⟩ b

theorem passiveLookup_eq (b : Bool) (w : W) :
    passiveCount b w = (fixedLookup b)[fourFourTwoRowIndex w]! := by
  have h (v : Fin 64) : ∀ b : Bool, passiveCount b (unpack v) = (fixedLookup b)[v.val]! := by
    fin_cases v <;> decide +kernel
  simpa only [unpack_read] using h ⟨fourFourTwoRowIndex w,read_lt _⟩ b

private theorem mask_eq (b : Bool) (w : W) (z : N) : z * actMap b w z = 1 ↔
    (normMasks[(maskClass b w).val]!).testBit (lowDigit z) = true := by
  have h (v : Fin 64) : ∀ (b : Bool) (z : N), z * actMap b (unpack v) z = 1 ↔
      (normMasks[(maskClass b (unpack v)).val]!).testBit (lowDigit z) = true := by
    fin_cases v <;> decide +kernel
  simpa only [unpack_read] using h ⟨fourFourTwoRowIndex w,read_lt _⟩ b z

private theorem pair_eq : ∀ a b : Fin classCount, Fintype.card {z : N //
    (normMasks[a.val]!).testBit (lowDigit z) = true ∧ (normMasks[b.val]!).testBit (lowDigit z) = true} =
    pairLookup[classCount * a.val + b.val]! := by
  intro a
  change Fin 23 at a
  fin_cases a <;> decide +kernel

theorem pairLookup_eq (b : Bool) (s t : W) : pairCount b s t =
    pairLookup[classCount * (normClass b)[fourFourTwoRowIndex s]! +
      (normClass b)[fourFourTwoRowIndex t]!]! := by
  unfold pairCount
  calc
    _ = _ := Fintype.card_congr (Equiv.subtypeEquivRight (fun z => and_congr (mask_eq b s z) (mask_eq b t z)))
    _ = _ := by rw [pair_eq,class_eq,class_eq]

end Erdos1160.FourTwoThree
