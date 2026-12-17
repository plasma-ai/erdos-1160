module

public import Erdos1160.FrattiniQuotientStructure
public import Erdos1160.OrderSixtyFourRootFreeProjection

/-!
# Group facts from checked quotient labels

The checked multiplication table proves the group equations used by
the rank-four relative relation bounds.
-/

@[expose] public section

namespace Erdos1160.Order128RootChart

open Subgroup

variable (c : Order128RootChart) (hc : c.Checked)
variable (hf : IsCentralTwoCocycle (order64DecodedCocycle c.parentIndex c.parentRoot))

/-- Interpret a chart label as an element of its root group. -/
abbrev rootDecode (a : Fin 64) : c.RootModel hf :=
  (order64RootLabels c.parentIndex).symm a

/-- The product of the squares of the listed labels. -/
def rootSquaresProduct (factors : List (Fin 64)) : Fin 64 :=
  factors.foldr (fun a b =>
    c.wordMul c.rightProducts (c.wordMul c.rightProducts a a) b) 0

include hc

/-- A label with square zero decodes to an element whose square is one. -/
theorem root_decode_square_eq_one (a : Fin 64)
    (h : c.wordMul c.rightProducts a a = 0) : c.rootDecode hf a ^ 2 = 1 := by
  calc
    c.rootDecode hf a ^ 2 = c.rootDecode hf a * c.rootDecode hf a := pow_two _
    _ = c.rootDecode hf (c.wordMul c.rightProducts a a) := (c.checkedWordMul_decode hc hf a a).symm
    _ = c.rootDecode hf 0 := congrArg (c.rootDecode hf) h
    _ = 1 := c.root_decode_zero hf

/-- Commuting labels decode to commuting group elements. -/
theorem root_decode_commute (a b : Fin 64)
    (h : c.wordMul c.rightProducts a b = c.wordMul c.rightProducts b a) :
    Commute (c.rootDecode hf a) (c.rootDecode hf b) := by
  calc
    c.rootDecode hf a * c.rootDecode hf b = c.rootDecode hf (c.wordMul c.rightProducts a b) :=
      (c.checkedWordMul_decode hc hf a b).symm
    _ = c.rootDecode hf (c.wordMul c.rightProducts b a) := congrArg (c.rootDecode hf) h
    _ = c.rootDecode hf b * c.rootDecode hf a := c.checkedWordMul_decode hc hf b a

/-- A label commuting with every label decodes to a central group element. -/
theorem root_decode_mem_center (a : Fin 64)
    (h : ∀ b, c.wordMul c.rightProducts a b = c.wordMul c.rightProducts b a) :
    c.rootDecode hf a ∈ center (c.RootModel hf) := by
  apply mem_center_iff.mpr
  intro b
  let e : c.RootModel hf ≃ Fin 64 := order64RootLabels c.parentIndex
  have hb : c.rootDecode hf (e b) = b := e.symm_apply_apply b
  rw [← hb]
  exact (c.root_decode_commute hc hf a (e b) (h (e b))).eq.symm

private theorem root_squares_product_mem_layer (factors : List (Fin 64)) :
    c.rootDecode hf (c.rootSquaresProduct factors) ∈
      exponentTwoLayer (⊤ : Subgroup (c.RootModel hf)) := by
  induction factors with
  | nil =>
    change c.rootDecode hf 0 ∈ exponentTwoLayer (⊤ : Subgroup (c.RootModel hf))
    have hz : c.rootDecode hf 0 = 1 := c.root_decode_zero hf
    rw [hz]
    exact one_mem _
  | cons a rest ih =>
    change c.rootDecode hf (c.wordMul c.rightProducts (c.wordMul c.rightProducts a a)
      (c.rootSquaresProduct rest)) ∈ exponentTwoLayer (⊤ : Subgroup (c.RootModel hf))
    have hprod : c.rootDecode hf
        (c.wordMul c.rightProducts (c.wordMul c.rightProducts a a) (c.rootSquaresProduct rest)) =
        c.rootDecode hf a ^ 2 * c.rootDecode hf (c.rootSquaresProduct rest) := by
      calc
        _ = c.rootDecode hf (c.wordMul c.rightProducts a a) *
            c.rootDecode hf (c.rootSquaresProduct rest) :=
          c.checkedWordMul_decode hc hf _ _
        _ = (c.rootDecode hf a * c.rootDecode hf a) *
            c.rootDecode hf (c.rootSquaresProduct rest) :=
          congrArg (· * c.rootDecode hf (c.rootSquaresProduct rest)) (c.checkedWordMul_decode hc hf a a)
        _ = _ := congrArg (· * c.rootDecode hf (c.rootSquaresProduct rest)) (pow_two _).symm
    rw [hprod]
    exact mul_mem (square_mem_exponentTwoLayer (mem_top (c.rootDecode hf a))) ih

/-- A witnessed product of squares belongs to the Frattini subgroup. -/
theorem root_decode_mem_frattini_of_squares (hQ : IsPGroup 2 (c.RootModel hf))
    (a : Fin 64) (factors : List (Fin 64)) (h : c.rootSquaresProduct factors = a) :
    c.rootDecode hf a ∈ frattini (c.RootModel hf) := by
  rw [← h, ← exponentTwoLayer_top_eq_frattini hQ]
  exact c.root_squares_product_mem_layer hc hf factors

end Erdos1160.Order128RootChart

/-- info: 'Erdos1160.Order128RootChart.root_decode_square_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Order128RootChart.root_decode_square_eq_one

/-- info: 'Erdos1160.Order128RootChart.root_decode_mem_center' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Order128RootChart.root_decode_mem_center

/-- info: 'Erdos1160.Order128RootChart.root_decode_mem_frattini_of_squares' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Order128RootChart.root_decode_mem_frattini_of_squares
