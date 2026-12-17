module

public import Mathlib.Data.ZMod.Basic

/-!
# Coordinates of the transvection reference outer group
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

/-- The coordinates for the marked outer automorphisms of the transvection reference. -/
abbrev SixteenTwoTwoOuterLabel := Fin 16 × ZMod 2 × ZMod 2

/-- The identity of the outer-coordinate multiplication. -/
def sixteenTwoTwoOuterOne : SixteenTwoTwoOuterLabel := (0, 0, 0)

/-- Multiply two outer coordinates, with the first output reduced modulo sixteen. -/
def sixteenTwoTwoOuterMul (a b : SixteenTwoTwoOuterLabel) : SixteenTwoTwoOuterLabel :=
  (Fin.ofNat 16 (a.1.val + b.1.val + 2 * a.1.val * b.1.val +
    8 * a.2.2.val * b.2.1.val), a.2.1 + b.2.1, a.2.2 + b.2.2)

/-- Evaluate an ordered product of the selected entries of a triple. -/
def sixteenTwoTwoOuterWord (a b c : SixteenTwoTwoOuterLabel) (m : Fin 8) :
    SixteenTwoTwoOuterLabel :=
  sixteenTwoTwoOuterMul
    (sixteenTwoTwoOuterMul
      (if m.val.testBit 0 then a else sixteenTwoTwoOuterOne)
      (if m.val.testBit 1 then b else sixteenTwoTwoOuterOne))
    (if m.val.testBit 2 then c else sixteenTwoTwoOuterOne)

end Erdos1160
