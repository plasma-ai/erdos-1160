module

public import Erdos1160.OrderEightCocycleCodes
import Mathlib.Tactic.FinCases

/-!
# Binary characters on the order-eight quotient tables

The words used to choose quotient lifts also determine a binary character
from its values on the generator letters.
-/

@[expose] public section

namespace Erdos1160

/-- Read one bit as an element of the binary field. -/
def packedCharacterBit (code i : ℕ) : ZMod 2 :=
  if code.testBit i then 1 else 0

/-- All binary characters on the five quotient tables, ordered by their bit codes. -/
def characterCodes (i : Fin 5) : List ℕ :=
  ![[0, 170], [0, 90, 170, 240],
    [0, 60, 90, 102, 150, 170, 204, 240], [0, 90, 170, 240], [0, 90, 170, 240]] i

/-- A packed binary character evaluated on a quotient table element. -/
def characterBit (code : ℕ) (a : Fin 8) : ZMod 2 :=
  packedCharacterBit code a.val

private def hasCharacterCode (i : Fin 5) (f : Fin 8 → ZMod 2) : Prop :=
  ∃ code ∈ characterCodes i, ∀ a, f a = characterBit code a

private instance (i : Fin 5) (f : Fin 8 → ZMod 2) : Decidable (hasCharacterCode i f) :=
  inferInstanceAs (Decidable (∃ code ∈ characterCodes i, ∀ a, f a = characterBit code a))

private def isBinaryCharacter (i : Fin 5) (f : Fin 8 → ZMod 2) : Prop :=
  ∀ a b, f (parentMul i a b) = f a + f b

private instance (i : Fin 5) (f : Fin 8 → ZMod 2) : Decidable (isBinaryCharacter i f) :=
  inferInstanceAs (Decidable (∀ a b, f (parentMul i a b) = f a + f b))

private def wordCharacter (i : Fin 5) (v₁ v₂ v₄ : ZMod 2) (a : Fin 8) : ZMod 2 :=
  ((parentWords i a).map (fun x => if x = 1 then v₁ else if x = 2 then v₂ else v₄)).sum

private theorem product_parentWords : ∀ (i : Fin 5) (a : Fin 8),
    (parentWords i a).foldr (parentMul i) 0 = a := by
  decide +kernel

private theorem parentWords_letters : ∀ (i : Fin 5) (a b : Fin 8),
    b ∈ parentWords i a → b = 1 ∨ b = 2 ∨ b = 4 := by
  decide +kernel

private theorem character_eq_wordCharacter (i : Fin 5) (f : Fin 8 → ZMod 2)
    (hf : isBinaryCharacter i f) (a : Fin 8) :
    f a = wordCharacter i (f 1) (f 2) (f 4) a := by
  have h0 : f 0 = 0 := by
    have h := hf 0 0
    rw [parentMul_one] at h
    exact add_left_cancel (h.symm.trans (add_zero (f 0)).symm)
  have hword (xs : List (Fin 8)) :
      f (xs.foldr (parentMul i) 0) = (xs.map f).sum := by
    induction xs with
    | nil => exact h0
    | cons x xs ih =>
      change f (parentMul i x (xs.foldr (parentMul i) 0)) = f x + (xs.map f).sum
      exact (hf x (xs.foldr (parentMul i) 0)).trans (congrArg (f x + ·) ih)
  calc
    f a = f ((parentWords i a).foldr (parentMul i) 0) := by rw [product_parentWords]
    _ = ((parentWords i a).map f).sum := hword _
    _ = wordCharacter i (f 1) (f 2) (f 4) a := by
      unfold wordCharacter
      congr 1
      apply List.map_congr_left
      intro x hx
      rcases parentWords_letters i a x hx with h | h | h <;> rw [h] <;> simp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem character_complete_check (i : Fin 5) :
    ∀ v₁ v₂ v₄ : ZMod 2, isBinaryCharacter i (wordCharacter i v₁ v₂ v₄) →
      hasCharacterCode i (wordCharacter i v₁ v₂ v₄) := by
  fin_cases i <;> decide +kernel

/-- A binary character on a quotient table is one of the listed codes. -/
theorem character_code_complete (i : Fin 5) (f : Fin 8 → ZMod 2)
    (hf : ∀ a b, f (parentMul i a b) = f a + f b) :
    ∃ code ∈ characterCodes i, ∀ a, f a = characterBit code a := by
  have he : f = wordCharacter i (f 1) (f 2) (f 4) := funext (character_eq_wordCharacter i f hf)
  have hword : isBinaryCharacter i (wordCharacter i (f 1) (f 2) (f 4)) := by
    change ∀ a b, wordCharacter i (f 1) (f 2) (f 4) (parentMul i a b) =
      wordCharacter i (f 1) (f 2) (f 4) a + wordCharacter i (f 1) (f 2) (f 4) b
    simpa only [← he] using hf
  obtain ⟨code, hmem, hcode⟩ := character_complete_check i (f 1) (f 2) (f 4) hword
  exact ⟨code, hmem, fun a => (congrFun he a).trans (hcode a)⟩

end Erdos1160
