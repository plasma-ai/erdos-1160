module

public import Erdos1160.SixteenTwoTwoFirstSylowCoordinates
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic

import Mathlib.Data.Fin.VecNotation

import Mathlib.Tactic.FinCases

/-!
# Binary involution signatures in the first reference Sylow group

The odd scalar coordinate has four choices for each square-one signature.
Commutation only depends on the remaining coordinates, so the pair and
triple census uses twenty signatures.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

open scoped BigOperators

/-- The square-one signatures record the two vector coordinates and the transvection bit. -/
structure SixteenTwoTwoFirstSignature where
  p₀ : Bool
  p₁ : Bool
  l₀ : Bool
  l₁ : Bool
  t : Bool

/-- The sixteen trivial-transvection signatures precede the four fixed signatures. -/
def sixteenTwoTwoFirstSignature (i : Fin 20) : SixteenTwoTwoFirstSignature :=
  if i.val < 16 then
    ⟨i.val.testBit 0, i.val.testBit 1, i.val.testBit 2, i.val.testBit 3, false⟩
  else
    ⟨i.val.testBit 0, false, false, i.val.testBit 1, true⟩

/-- Test whether labels of two square-one signatures commute. -/
def sixteenTwoTwoFirstSigCommutes (i j : Fin 20) : Bool :=
  let x := sixteenTwoTwoFirstSignature i
  let y := sixteenTwoTwoFirstSignature j
  (xor (x.l₀ && y.p₀) (x.l₁ && y.p₁) == xor (y.l₀ && x.p₀) (y.l₁ && x.p₁)) &&
    ((x.t && y.p₁) == (y.t && x.p₁)) && ((y.t && x.l₀) == (x.t && y.l₀))

/-- Number of square-one labels over a signature after removing the identity. -/
def sixteenTwoTwoFirstNonidentityWeight (i : Fin 20) : ℕ :=
  if i = 0 then 3 else 4

/-- Number of ordered independent commuting pairs over two signatures. -/
def sixteenTwoTwoFirstPairWeight (i j : Fin 20) : ℕ :=
  if sixteenTwoTwoFirstSigCommutes i j then
    sixteenTwoTwoFirstNonidentityWeight i * sixteenTwoTwoFirstNonidentityWeight j -
      if i = j then sixteenTwoTwoFirstNonidentityWeight i else 0
  else 0

/-- Number of labels of square one commuting with both signatures. -/
def sixteenTwoTwoFirstCommonWeight (i j : Fin 20) : ℕ :=
  ∑ k : Fin 20, if sixteenTwoTwoFirstSigCommutes i k && sixteenTwoTwoFirstSigCommutes j k then 4 else 0

/-- A third independent entry must avoid the four elements of the first pair's span. -/
def sixteenTwoTwoFirstThirdWeight (i j : Fin 20) : ℕ :=
  sixteenTwoTwoFirstCommonWeight i j - 4

/-- There are 184 ordered commuting pairs of signatures. -/
theorem sixteenTwoTwo_first_sig_commuting_pairs :
    (∑ i : Fin 20, ∑ j : Fin 20, if sixteenTwoTwoFirstSigCommutes i j then 1 else 0) = 184 := by
  decide +kernel

set_option maxRecDepth 12000 in
/-- There are 1184 ordered pairwise commuting triples of signatures. -/
theorem sixteenTwoTwo_first_sig_commuting_triples :
    (∑ i : Fin 20, ∑ j : Fin 20, ∑ k : Fin 20,
      if sixteenTwoTwoFirstSigCommutes i j && sixteenTwoTwoFirstSigCommutes i k &&
        sixteenTwoTwoFirstSigCommutes j k then 1 else 0) = 1184 := by
  decide +kernel

/-- There are 79 labels of square one other than the identity. -/
theorem sixteenTwoTwo_first_nonidentity_weight_sum :
    (∑ i : Fin 20, sixteenTwoTwoFirstNonidentityWeight i) = 79 := by
  decide +kernel

/-- There are 2706 ordered independent commuting pairs of labels. -/
theorem sixteenTwoTwo_first_pair_weight_sum :
    (∑ i : Fin 20, ∑ j : Fin 20, sixteenTwoTwoFirstPairWeight i j) = 2706 := by
  decide +kernel

set_option maxRecDepth 12000 in
/-- There are 56280 ordered independent commuting triples of labels. -/
theorem sixteenTwoTwo_first_triple_weight_sum :
    (∑ i : Fin 20, ∑ j : Fin 20,
      sixteenTwoTwoFirstPairWeight i j * sixteenTwoTwoFirstThirdWeight i j) = 56280 := by
  decide +kernel

local notation "L" => SixteenTwoTwoFirstSylowLabel

private def bit (b : Bool) : ZMod 2 :=
  if b then 1 else 0

/-- Read a square-one label from its signature and one of its four scalar choices. -/
@[no_expose] def sixteenTwoTwoFirstInvolutionLabel (i : Fin 20) (d : Fin 4) : L :=
  let x := sixteenTwoTwoFirstSignature i
  let oddDot := xor (x.l₀ && x.p₀) (x.l₁ && x.p₁)
  let s : Fin 16 := if oddDot then ![3, 4, 11, 12] d else ![0, 7, 8, 15] d
  (s, (bit x.p₀, bit x.p₁), (bit x.l₀, bit x.l₁), bit x.t)

/-- Compute the signature of a square-one label. -/
def sixteenTwoTwoFirstInvolutionSignature (x : L) : Fin 20 :=
  let p := x.2.1
  let l := x.2.2.1
  if x.2.2.2 = 0 then
    Fin.ofNat 20 (p.1.val + 2 * p.2.val + 4 * l.1.val + 8 * l.2.val)
  else
    Fin.ofNat 20 (16 + p.1.val + 2 * l.2.val)

/-- Recover the scalar-choice index of a square-one label. -/
def sixteenTwoTwoFirstInvolutionDigit (x : L) : Fin 4 :=
  let p := x.2.1
  let l := x.2.2.1
  let oddDot := l.1 * p.1 + l.2 * p.2
  let s := x.1.val
  Fin.ofNat 4 (2 * (s / 8) + (if oddDot = 0 then s % 2 else 1 - s % 2))

/-- The signature and scalar digit recover each square-one label. -/
theorem sixteenTwoTwo_first_involution_readback : ∀ x : L,
    sixteenTwoTwoFirstSylowMul x x = sixteenTwoTwoFirstSylowOne →
    sixteenTwoTwoFirstInvolutionLabel (sixteenTwoTwoFirstInvolutionSignature x)
      (sixteenTwoTwoFirstInvolutionDigit x) = x := by
  decide +kernel

/-- The identity has signature zero and scalar digit zero. -/
theorem sixteenTwoTwo_first_involution_identity_code :
    sixteenTwoTwoFirstInvolutionLabel 0 0 = sixteenTwoTwoFirstSylowOne := by
  decide +kernel

/-- All four scalar choices give distinct labels of square one in the stated signature. -/
theorem sixteenTwoTwo_first_involution_decode : ∀ (i : Fin 20) (d : Fin 4),
    let x := sixteenTwoTwoFirstInvolutionLabel i d
    sixteenTwoTwoFirstSylowMul x x = sixteenTwoTwoFirstSylowOne ∧
      sixteenTwoTwoFirstInvolutionSignature x = i ∧ sixteenTwoTwoFirstInvolutionDigit x = d := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
/-- Scalar choices do not affect commutation of square-one labels. -/
theorem sixteenTwoTwo_first_involution_commute_iff : ∀ (i j : Fin 20) (d e : Fin 4),
    let x := sixteenTwoTwoFirstInvolutionLabel i d
    let y := sixteenTwoTwoFirstInvolutionLabel j e
    sixteenTwoTwoFirstSylowMul x y = sixteenTwoTwoFirstSylowMul y x ↔
      sixteenTwoTwoFirstSigCommutes i j = true := by
  intro i
  fin_cases i <;> decide +kernel

end Erdos1160
