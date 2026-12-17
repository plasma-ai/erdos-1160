module

public import Erdos1160.SixteenTwoTwoFirstSylowNormalization

/-!
# Multiplication labels for the abelian reference

After normalizing the binary block, the two short images are read from
one upper-transvection exponent and two high involution coordinates.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

local notation "A" => SixteenTwoTwoFirstModel
local notation "V" => SixteenTwoTwoFirstLow
local notation "L" => SixteenTwoTwoFirstSylowLabel
local notation "S" => sixteenTwoTwoFirstSylow
local notation "elt" => sixteenTwoTwoFirstElement
local notation "odd" => sixteenTwoTwoFirstOdd
local notation "ht" => sixteenTwoTwoFirstHeight
local notation "par" => sixteenTwoTwoFirstParity
local notation "col" => sixteenTwoTwoFirstColumn
local notation "row" => sixteenTwoTwoFirstRow
local notation "dot" => sixteenTwoTwoFirstDot
local notation "x" => elt 1 0
local notation "y" => elt 0 (1, 0)
local notation "z" => elt 0 (0, 1)

private def readLabel (a b c : A) : L :=
  (Fin.ofNat 16 (a.toAdd.1.val / 2), a.toAdd.2,
    (↑(b.toAdd.1.val / 16), ↑(c.toAdd.1.val / 16)), c.toAdd.2.1)

/-- The fixed Sylow label of an actual automorphism. -/
@[no_expose] def sixteenTwoTwoFirstSylowLabelOf (a : S) : L :=
  readLabel (a.val x) (a.val y) (a.val z)

local notation "label" => sixteenTwoTwoFirstSylowLabelOf

private theorem odd_readback : ∀ s : Fin 16, Fin.ofNat 16 ((odd s).val / 2) = s := by
  decide +kernel

private theorem height_readback : ∀ h : ZMod 2, (↑((ht h).val / 16) : ZMod 2) = h := by
  decide +kernel

private theorem label_coordinates (a : S) (b : SixteenTwoTwoFirstAutCoordinates a.val) :
    label a = (b.high, b.column, b.row, b.shortOne.1) := by
  unfold sixteenTwoTwoFirstSylowLabelOf
  rw [b.image_high, b.image_short_zero, b.image_short_one]
  exact Prod.ext (odd_readback b.high) (Prod.ext rfl
    (Prod.ext (Prod.ext (height_readback b.row.1) (height_readback b.row.2)) rfl))

private theorem short_coordinates (a : S) (b : SixteenTwoTwoFirstAutCoordinates a.val) :
    b.shortZero = (1, 0) ∧ b.shortOne = (b.shortOne.1, 1) := by
  have h₀ := sixteenTwoTwoFirstLowAction_apply a.val b (1, 0)
  have h₁ := sixteenTwoTwoFirstLowAction_apply a.val b (0, 1)
  change (sixteenTwoTwoFirstLowAction a.val (Multiplicative.ofAdd (1, 0))).toAdd =
    (1 : ZMod 2) • b.shortZero + (0 : ZMod 2) • b.shortOne at h₀
  change (sixteenTwoTwoFirstLowAction a.val (Multiplicative.ofAdd (0, 1))).toAdd =
    (0 : ZMod 2) • b.shortZero + (1 : ZMod 2) • b.shortOne at h₁
  simp only [one_smul, zero_smul, add_zero, zero_add] at h₀ h₁
  rcases sixteenTwoTwoFirstSylow_low_cases a with h | h
  · rw [h, MulAut.one_apply] at h₀ h₁
    have hs := congrArg (fun v : V => v.2) h₁.symm
    change b.shortOne.2 = 1 at hs
    exact ⟨h₀.symm, Prod.ext rfl hs⟩
  · rw [h, sixteenTwoTwoFirstTransvection_apply] at h₀ h₁
    have hs := congrArg (fun v : V => v.2) h₁.symm
    change b.shortOne.2 = 1 at hs
    exact ⟨h₀.symm, Prod.ext rfl hs⟩

private theorem column_readback : ∀ (t : ZMod 2) (v : V),
    v.1 • ((1, 0) : V) + v.2 • ((t, 1) : V) = col t v := by
  decide +kernel

private def evalLabel (a : L) (u : ZMod 32) (v : V) : A :=
  elt (odd a.1 * u + ht (dot a.2.2.1 v)) (par u • a.2.1 + col a.2.2.2 v)

private theorem eval_of_label (a : S) (u : ZMod 32) (v : V) :
    a.val (elt u v) = evalLabel (label a) u v := by
  let b := sixteenTwoTwoFirst_aut_coordinates a.val
  rw [label_coordinates a b, sixteenTwoTwoFirst_aut_apply a.val b, (short_coordinates a b).1]
  have h := (short_coordinates a b).2
  have hv := congrArg (fun w : V => v.1 • ((1, 0) : V) + v.2 • w) h
  rw [column_readback] at hv
  change elt (odd b.high * u + ht (dot b.row v))
    (par u • b.column + (v.1 • ((1, 0) : V) + v.2 • b.shortOne)) = _
  unfold evalLabel
  rw [hv]

/-- The coordinates distinguish the actual Sylow automorphisms. -/
theorem sixteenTwoTwoFirstSylowLabelOf_injective : Function.Injective label := by
  intro a b h
  apply Subtype.ext
  apply MulEquiv.ext
  intro g
  change a.val (elt g.toAdd.1 g.toAdd.2) = b.val (elt g.toAdd.1 g.toAdd.2)
  rw [eval_of_label a, eval_of_label b, h]

/-- The actual identity has the identity label. -/
theorem sixteenTwoTwoFirstSylowLabelOf_one :
    label 1 = sixteenTwoTwoFirstSylowOne := by
  change readLabel x y z = sixteenTwoTwoFirstSylowOne
  decide +kernel

private theorem eval_high : ∀ a : L, evalLabel a 1 0 = elt (odd a.1) a.2.1 := by
  decide +kernel

private theorem eval_short_zero : ∀ (a : L) (h : ZMod 2),
    evalLabel a (ht h) (1, 0) = elt (ht (h + a.2.2.1.1)) (1, 0) := by
  decide +kernel

private theorem eval_short_one : ∀ (a : L) (h t : ZMod 2),
    evalLabel a (ht h) (t, 1) = elt (ht (h + (row t a.2.2.1).2)) (t + a.2.2.2, 1) := by
  decide +kernel

private theorem parity_odd : ∀ s : Fin 16, par (odd s) = 1 := by
  decide +kernel

private theorem half_product : ∀ (s t : Fin 16) (e : ZMod 2),
    Fin.ofNat 16 ((odd s * odd t + ht e).val / 2) =
      Fin.ofNat 16 (s.val + t.val + 2 * s.val * t.val + 8 * e.val) := by
  decide +kernel

private theorem eval_low_zero (a : L) : evalLabel a 0 (1, 0) = elt (ht a.2.2.1.1) (1, 0) := by
  simpa only [show ht (0 : ZMod 2) = 0 by decide +kernel, zero_add] using eval_short_zero a 0

private theorem eval_low_one (a : L) : evalLabel a 0 (0, 1) = elt (ht a.2.2.1.2) (a.2.2.2, 1) := by
  simpa [show ht (0 : ZMod 2) = 0 by decide +kernel, sixteenTwoTwoFirstRow] using eval_short_one a 0 0

private theorem label_product_readback (a b : L) :
    readLabel (evalLabel a (odd b.1) b.2.1)
      (elt (ht (b.2.2.1.1 + a.2.2.1.1)) (1, 0))
      (elt (ht (b.2.2.1.2 + (row b.2.2.2 a.2.2.1).2)) (b.2.2.2 + a.2.2.2, 1)) =
      sixteenTwoTwoFirstSylowMul a b := by
  unfold readLabel evalLabel sixteenTwoTwoFirstSylowMul
  change
    (Fin.ofNat 16 ((odd a.1 * odd b.1 + ht (dot a.2.2.1 b.2.1)).val / 2),
      par (odd b.1) • a.2.1 + col a.2.2.2 b.2.1,
      ((↑((ht (b.2.2.1.1 + a.2.2.1.1)).val / 16) : ZMod 2),
        (↑((ht (b.2.2.1.2 + (row b.2.2.2 a.2.2.1).2)).val / 16) : ZMod 2)),
      b.2.2.2 + a.2.2.2) = _
  rw [half_product, parity_odd, one_smul, height_readback, height_readback, add_comm b.2.2.2 a.2.2.2]
  rfl

/-- Multiplication of the labels is multiplication of actual automorphisms. -/
theorem sixteenTwoTwoFirstSylowLabelOf_mul (a b : S) :
    label (a * b) = sixteenTwoTwoFirstSylowMul (label a) (label b) := by
  change readLabel (a.val (b.val x)) (a.val (b.val y)) (a.val (b.val z)) = _
  rw [eval_of_label b 1 0, eval_high, eval_of_label b 0 (1, 0), eval_low_zero,
    eval_of_label b 0 (0, 1), eval_low_one]
  rw [eval_of_label a (odd (label b).1) (label b).2.1,
    eval_of_label a (ht (label b).2.2.1.1) (1, 0), eval_short_zero,
    eval_of_label a (ht (label b).2.2.1.2) ((label b).2.2.2, 1), eval_short_one]
  exact label_product_readback (label a) (label b)

end Erdos1160
