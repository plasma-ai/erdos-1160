module

public import Mathlib.Algebra.Group.End
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.ZMod.Basic
import all Erdos1160.KleinLiftOrbits

/-!
# Changes of basis for the Klein four group

Every ordered pair of distinct nonidentity elements gives an automorphism
with that pair as the images of the two standard generators.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

/-- The nonidentity elements of the Klein four group, in the order of its standard generators
followed by their product. -/
def kleinFourNonidentity (i : Fin 3) : Multiplicative (ZMod 2 × ZMod 2) :=
  Multiplicative.ofAdd (![(1, 0), (0, 1), (1, 1)] i)

private def basisPerm (i j : Fin 3) : Equiv.Perm (Fin 3) :=
  let p := Equiv.swap 0 i
  p.trans (Equiv.swap (p 1) j)

private theorem basisPerm_zero (i j : Fin 3) (h : i ≠ j) : basisPerm i j 0 = i := by
  change Equiv.swap ((Equiv.swap 0 i) 1) j ((Equiv.swap 0 i) 0) = i
  rw [Equiv.swap_apply_left]
  apply Equiv.swap_apply_of_ne_of_ne _ h
  intro h'
  exact (by decide : (0 : Fin 3) ≠ 1)
    ((Equiv.swap 0 i).injective ((Equiv.swap_apply_left 0 i).trans h'))

private theorem basisPerm_one (i j : Fin 3) : basisPerm i j 1 = j :=
  Equiv.swap_apply_left ((Equiv.swap 0 i) 1) j

/-- The change of basis with the prescribed distinct nonidentity generator images. -/
@[no_expose] def kleinFourBasisChange (i j : Fin 3) (_h : i ≠ j) :
    MulAut (Multiplicative (ZMod 2 × ZMod 2)) :=
  kleinPermAut (basisPerm i j)

@[simp]
theorem kleinFourBasisChange_apply_x (i j : Fin 3) (h : i ≠ j) :
    kleinFourBasisChange i j h (Multiplicative.ofAdd (1, 0)) = kleinFourNonidentity i := by
  change kleinPermAut (basisPerm i j) (kleinPointEquiv (some 0)) = kleinPointEquiv (some i)
  rw [kleinPermAut_onPoint, Option.map_some, basisPerm_zero i j h]

@[simp]
theorem kleinFourBasisChange_apply_y (i j : Fin 3) (h : i ≠ j) :
    kleinFourBasisChange i j h (Multiplicative.ofAdd (0, 1)) = kleinFourNonidentity j := by
  change kleinPermAut (basisPerm i j) (kleinPointEquiv (some 1)) = kleinPointEquiv (some j)
  rw [kleinPermAut_onPoint, Option.map_some, basisPerm_one]

/--
info: 'Erdos1160.kleinFourBasisChange_apply_x' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms kleinFourBasisChange_apply_x

/--
info: 'Erdos1160.kleinFourBasisChange_apply_y' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms kleinFourBasisChange_apply_y

end Erdos1160
