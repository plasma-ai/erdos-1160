module

public import Mathlib.Algebra.Group.MinimalAxioms
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.ZMod.Basic

/-!
# Order-eight quotient coordinates

The five table indices correspond to the cyclic, mixed abelian, elementary
abelian, dihedral, and quaternion groups. The identity has code zero.
-/

@[expose] public section

namespace Erdos1160

/-- Multiply the two quotient coordinates, encoded with the first coordinate
in the low two bits. -/
def parentMul (i : Fin 5) (a b : Fin 8) : Fin 8 :=
  match i.val with
  | 0 => a + b
  | 1 => Fin.ofNat 8 ((a.val + b.val) % 4 + 4 * ((a.val / 4 + b.val / 4) % 2))
  | 2 => Fin.ofNat 8 (a.val ^^^ b.val)
  | k =>
    let e := a.val / 4
    let f := b.val / 4
    let r := if f = 0 then a.val % 4 else 4 - a.val % 4
    let twist := if k = 4 then 2 * e * f else 0
    Fin.ofNat 8 ((r + b.val % 4 + twist) % 4 + 4 * ((e + f) % 2))

/-- The inverse of an encoded quotient element. -/
def parentInv (i : Fin 5) (a : Fin 8) : Fin 8 :=
  match i.val with
  | 0 => -a
  | 1 => Fin.ofNat 8 ((4 - a.val % 4) % 4 + 4 * (a.val / 4))
  | 2 => a
  | k =>
    if a.val < 4 then
      Fin.ofNat 8 ((4 - a.val) % 4)
    else if k = 4 then
      Fin.ofNat 8 (4 + (a.val + 2) % 4)
    else
      a

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem parentMul_assoc : ∀ (i : Fin 5) (a b c : Fin 8),
    parentMul i (parentMul i a b) c = parentMul i a (parentMul i b c) := by
  decide +kernel

theorem parentMul_one : ∀ (i : Fin 5) (a : Fin 8), parentMul i 0 a = a := by
  decide +kernel

theorem parentMul_inv : ∀ (i : Fin 5) (a : Fin 8),
    parentMul i (parentInv i a) a = 0 := by
  decide +kernel

/-- The group carried by an order-eight quotient table. -/
@[instance_reducible]
def orderEightParentGroup (i : Fin 5) : Group (Fin 8) := by
  let : Mul (Fin 8) := ⟨parentMul i⟩
  let : One (Fin 8) := ⟨0⟩
  let : Inv (Fin 8) := ⟨parentInv i⟩
  exact Group.ofLeftAxioms (parentMul_assoc i) (parentMul_one i) (parentMul_inv i)

/-- The edges at which the product sections take the prescribed lift. -/
def gaugeEdges (i : Fin 5) : List (Fin 8 × Fin 8) :=
  ![[(1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1)],
    [(1, 1), (1, 4), (2, 1), (2, 4), (3, 4)],
    [(1, 2), (1, 4), (2, 4), (3, 4)],
    [(1, 1), (1, 4), (4, 1), (2, 1), (2, 4)],
    [(1, 1), (1, 4), (4, 1), (2, 1), (2, 4)]] i

/-- The ordered generator letters in the chosen word for a quotient element. -/
def parentWords (i : Fin 5) (a : Fin 8) : List (Fin 8) :=
  match i.val with
  | 0 => List.replicate a.val 1
  | 1 => ![[], [1], [1, 1], [1, 1, 1], [4], [1, 4], [1, 1, 4], [1, 1, 1, 4]] a
  | 2 => ![[], [1], [2], [1, 2], [4], [1, 4], [2, 4], [1, 2, 4]] a
  | _ => ![[], [1], [1, 1], [1, 1, 1], [4], [4, 1], [1, 1, 4], [1, 4]] a

end Erdos1160
