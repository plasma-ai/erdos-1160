module

public import Mathlib.Data.ZMod.Basic

/-!
# Coordinates of the fixed Sylow automorphisms of the abelian reference

A label records the odd scalar on the cyclic generator, its binary image,
the two high involution coordinates, and the binary transvection exponent.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

/-- Coordinates of the fixed Sylow automorphisms. -/
abbrev SixteenTwoTwoFirstSylowLabel :=
  Fin 16 × (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2) × ZMod 2

/-- The identity Sylow label. -/
def sixteenTwoTwoFirstSylowOne : SixteenTwoTwoFirstSylowLabel := (0, (0, 0), (0, 0), 0)

/-- A power of the transvection acts on a binary column. -/
def sixteenTwoTwoFirstColumn (t : ZMod 2) (v : ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 :=
  (v.1 + t * v.2, v.2)

/-- A power of the transvection acts on a binary row. -/
def sixteenTwoTwoFirstRow (t : ZMod 2) (a : ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 :=
  (a.1, a.2 + a.1 * t)

/-- Evaluation of a binary row on a binary column. -/
def sixteenTwoTwoFirstDot (a v : ZMod 2 × ZMod 2) : ZMod 2 :=
  a.1 * v.1 + a.2 * v.2

/-- The product of two fixed Sylow labels. -/
def sixteenTwoTwoFirstSylowMul (a b : SixteenTwoTwoFirstSylowLabel) :
    SixteenTwoTwoFirstSylowLabel :=
  (Fin.ofNat 16 (a.1.val + b.1.val + 2 * a.1.val * b.1.val +
    8 * (sixteenTwoTwoFirstDot a.2.2.1 b.2.1).val),
    a.2.1 + sixteenTwoTwoFirstColumn a.2.2.2 b.2.1,
    b.2.2.1 + sixteenTwoTwoFirstRow b.2.2.2 a.2.2.1,
    a.2.2.2 + b.2.2.2)

end Erdos1160
