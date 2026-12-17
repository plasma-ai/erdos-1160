module

public import Erdos1160.OrderSixteenBinaryCharacterData
public import Erdos1160.OrderSixteenCocycleData
import Mathlib.Tactic.FinCases

/-!
# Completeness of binary characters on the order-sixteen quotient tables

The chosen words determine a binary character from at most four values on
generator labels. The finite assignments give the listed characters.
-/

@[expose] public section

namespace Erdos1160

private def isOrder16Char (i : Fin 14) (f : Fin 16 → ZMod 2) : Prop :=
  ∀ a b, f (orderSixteenCocycleParentMul i a b) = f a + f b

private instance (i : Fin 14) (f : Fin 16 → ZMod 2) : Decidable (isOrder16Char i f) :=
  @Nat.decidableForallFin _ _ fun _ =>
    @Nat.decidableForallFin _ _ fun _ =>
      inferInstanceAs (Decidable (_ = (_ : ZMod 2)))

private def hasOrder16CharIndex (i : Fin 14) (f : Fin 16 → ZMod 2) : Prop :=
  ∃ h : Fin (order16CharCount i), ∀ a, f a = order16Char i h.val a

private instance (i : Fin 14) (f : Fin 16 → ZMod 2) : Decidable (hasOrder16CharIndex i f) :=
  inferInstanceAs (Decidable (∃ h : Fin (order16CharCount i), ∀ a, f a = order16Char i h.val a))

private def letterIndex (i : Fin 14) (a : Fin 16) : Fin 4 :=
  Fin.ofNat 4 ((order16Generators i).idxOf a)

private def generatorAt (i : Fin 14) (j : Fin 4) : Fin 16 :=
  ((order16Generators i)[j.val]?).getD 0

private def wordCharacter (i : Fin 14) (values : Fin 4 → ZMod 2) (a : Fin 16) : ZMod 2 :=
  ((orderSixteenGaugeWords i a).map (fun x => values (letterIndex i x))).sum

private theorem product_orderSixteenGaugeWords (i : Fin 14) :
    ∀ a : Fin 16, (orderSixteenGaugeWords i a).foldr (orderSixteenCocycleParentMul i) 0 = a := by
  fin_cases i <;> decide +kernel

private theorem recover_letter (i : Fin 14) :
    ∀ a b : Fin 16, b ∈ orderSixteenGaugeWords i a → generatorAt i (letterIndex i b) = b := by
  fin_cases i <;> decide +kernel

private theorem character_eq_wordCharacter (i : Fin 14) (f : Fin 16 → ZMod 2)
    (h0 : f 0 = 0) (hf : isOrder16Char i f) (a : Fin 16) :
    f a = wordCharacter i (f ∘ generatorAt i) a := by
  have hword (xs : List (Fin 16)) :
      f (xs.foldr (orderSixteenCocycleParentMul i) 0) = (xs.map f).sum := by
    induction xs with
    | nil => exact h0
    | cons x xs ih =>
      change f (orderSixteenCocycleParentMul i x (xs.foldr (orderSixteenCocycleParentMul i) 0)) =
        f x + (xs.map f).sum
      exact (hf x (xs.foldr (orderSixteenCocycleParentMul i) 0)).trans (congrArg (f x + ·) ih)
  calc
    f a = f ((orderSixteenGaugeWords i a).foldr (orderSixteenCocycleParentMul i) 0) := by
      rw [product_orderSixteenGaugeWords]
    _ = ((orderSixteenGaugeWords i a).map f).sum := hword _
    _ = wordCharacter i (f ∘ generatorAt i) a := by
      unfold wordCharacter
      congr 1
      apply List.map_congr_left
      intro x hx
      simp only [Function.comp_apply, recover_letter i a x hx]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem character_complete_check (i : Fin 14) :
    ∀ a b c d : ZMod 2,
      hasOrder16CharIndex i (wordCharacter i ![a, b, c, d]) ∨
        ¬ isOrder16Char i (wordCharacter i ![a, b, c, d]) := by
  fin_cases i <;> decide +kernel

/-- Each list contains the trivial character. -/
theorem order16CharCount_pos (i : Fin 14) : 0 < order16CharCount i := by
  fin_cases i <;> decide +kernel

/-- The first listed binary character is trivial. -/
theorem order16Char_zero_index (i : Fin 14) : ∀ a : Fin 16, order16Char i 0 a = 0 := by
  fin_cases i <;> decide +kernel

/-- Each listed binary character sends the identity to zero. -/
theorem order16Char_at_identity (i : Fin 14) :
    ∀ j : Fin (order16CharCount i), order16Char i j.val 0 = 0 := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- Each listed binary character preserves multiplication. -/
theorem order16Char_mul (i : Fin 14) :
    ∀ (j : Fin (order16CharCount i)) (a b : Fin 16),
      order16Char i j.val (orderSixteenCocycleParentMul i a b) =
        order16Char i j.val a + order16Char i j.val b := by
  fin_cases i <;> decide +kernel

/-- Every binary character on a quotient table has one of the listed indices. -/
theorem order16Char_complete (i : Fin 14) (f : Fin 16 → ZMod 2) (h0 : f 0 = 0)
    (hf : ∀ a b, f (orderSixteenCocycleParentMul i a b) = f a + f b) :
    ∃ h : Fin (order16CharCount i), ∀ a, f a = order16Char i h.val a := by
  let values := f ∘ generatorAt i
  have hword : f = wordCharacter i values := funext (character_eq_wordCharacter i f h0 hf)
  have hmul : isOrder16Char i (wordCharacter i values) := by
    rw [← hword]
    exact hf
  have hvalues : values = ![values 0, values 1, values 2, values 3] := by
    funext j
    fin_cases j <;> rfl
  have hcases : hasOrder16CharIndex i (wordCharacter i values) ∨
      ¬ isOrder16Char i (wordCharacter i values) := by
    rw [hvalues]
    exact character_complete_check i (values 0) (values 1) (values 2) (values 3)
  obtain ⟨j, h⟩ := hcases.resolve_right (not_not_intro hmul)
  exact ⟨j, fun a => (congrFun hword a).trans (h a)⟩

end Erdos1160
