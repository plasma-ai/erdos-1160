module

public import Mathlib.Data.ZMod.Basic

/-!
# Coordinates of the shear reference outer group

The odd unit modulo sixteen is encoded by its half-coordinate. The four
binary coordinates record the middle and last coordinates of the high
generator, the height of the central generator, and the middle coordinate
of the complement generator.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

/-- The five coordinates for outer automorphisms of the shear reference. -/
abbrev SixteenTwoTwoShearOuterLabel := Fin 8 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2

/-- The identity in the shear outer coordinates. -/
def sixteenTwoTwoShearOuterOne : SixteenTwoTwoShearOuterLabel := (0, 0, 0, 0, 0)

/-- The product in the shear outer coordinates. -/
def sixteenTwoTwoShearOuterMul (p q : SixteenTwoTwoShearOuterLabel) :
    SixteenTwoTwoShearOuterLabel :=
  (Fin.ofNat 8 (p.1.val + q.1.val + 2 * p.1.val * q.1.val),
    p.2.1 + q.2.1 + p.2.2.2.2 * q.2.2.1,
    p.2.2.1 + q.2.2.1,
    p.2.2.2.1 + q.2.2.2.1,
    p.2.2.2.2 + q.2.2.2.2)

/-- The ordered word selected from a triple by three binary digits. -/
def sixteenTwoTwoShearOuterWord (a b c : SixteenTwoTwoShearOuterLabel) (m : Fin 8) :
    SixteenTwoTwoShearOuterLabel :=
  sixteenTwoTwoShearOuterMul
    (sixteenTwoTwoShearOuterMul
      (if m.val.testBit 0 then a else sixteenTwoTwoShearOuterOne)
      (if m.val.testBit 1 then b else sixteenTwoTwoShearOuterOne))
    (if m.val.testBit 2 then c else sixteenTwoTwoShearOuterOne)

end Erdos1160
