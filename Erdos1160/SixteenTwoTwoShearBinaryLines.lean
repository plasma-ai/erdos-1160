module

public import Erdos1160.SixteenTwoTwoShearOuterCoordinates

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.VecNotation

/-!
# The two binary lines in the shear outer group

The square-one labels over either line form a binary space of dimension
five. The two parametrizations agree on the last-coordinate-zero space.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

local notation "L" => SixteenTwoTwoShearOuterLabel
local notation "V" => (Fin 5 → ZMod 2)

/-- The vanishing coordinate is f for the first line and w for the second. -/
def sixteenTwoTwoShearInactive (b : Bool) (x : L) : ZMod 2 :=
  if b then x.2.2.1 else x.2.2.2.2

/-- Binary coordinates for a square-one label on one of the two lines. -/
def sixteenTwoTwoShearLineValue (b : Bool) (v : V) : L :=
  let s : Fin 8 :=
    if v 0 = 0 then (if v 1 = 0 then 0 else 4)
    else (if v 1 = 0 then 7 else 3)
  (s, v 2, if b then 0 else v 4, v 3, if b then v 4 else 0)

private def lineDecode (b : Bool) (x : L) : V :=
  fun i => ![if x.1 = 3 ∨ x.1 = 7 then 1 else 0,
    if x.1 = 3 ∨ x.1 = 4 then 1 else 0, x.2.1, x.2.2.2.1,
    if b then x.2.2.2.2 else x.2.2.1] i

private theorem decode_line_apply : ∀ (b : Bool) (v : V) (i : Fin 5),
    lineDecode b (sixteenTwoTwoShearLineValue b v) i = v i := by
  decide +kernel

/-- The binary parametrization separates labels on each line. -/
theorem sixteenTwoTwoShearLineValue_injective (b : Bool) :
    Function.Injective (sixteenTwoTwoShearLineValue b) := by
  intro v w h
  funext i
  rw [← decode_line_apply b v i, ← decode_line_apply b w i, h]

private theorem line_decode_check : ∀ (b : Bool) (x : L),
    sixteenTwoTwoShearOuterMul x x = sixteenTwoTwoShearOuterOne →
    sixteenTwoTwoShearInactive b x = 0 →
    sixteenTwoTwoShearLineValue b (lineDecode b x) = x := by
  decide +kernel

/-- Every square-one label on a line has binary coordinates. -/
theorem exists_sixteenTwoTwoShearLineValue (b : Bool) (x : L)
    (hsq : sixteenTwoTwoShearOuterMul x x = sixteenTwoTwoShearOuterOne)
    (hline : sixteenTwoTwoShearInactive b x = 0) :
    ∃ v : V, sixteenTwoTwoShearLineValue b v = x :=
  ⟨lineDecode b x, line_decode_check b x hsq hline⟩

/-- The zero vector gives the identity label. -/
theorem sixteenTwoTwoShearLineValue_zero : ∀ b : Bool,
    sixteenTwoTwoShearLineValue b 0 = sixteenTwoTwoShearOuterOne := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
/-- Addition of binary coordinates gives outer multiplication on either line. -/
theorem sixteenTwoTwoShearLineValue_add : ∀ (b : Bool) (v w : V),
    sixteenTwoTwoShearLineValue b (v + w) =
      sixteenTwoTwoShearOuterMul (sixteenTwoTwoShearLineValue b v)
        (sixteenTwoTwoShearLineValue b w) := by
  intro b
  cases b <;> decide +kernel

/-- Both parametrizations agree when the line coordinate is zero. -/
theorem sixteenTwoTwoShearLineValue_common : ∀ v : V, v 4 = 0 →
    sixteenTwoTwoShearLineValue true v = sixteenTwoTwoShearLineValue false v := by
  decide +kernel

private theorem square_cross_zero (x : L)
    (h : sixteenTwoTwoShearOuterMul x x = sixteenTwoTwoShearOuterOne) :
    x.2.2.2.2 * x.2.2.1 = 0 := by
  have ht := congrArg (fun y : L => y.2.1) h
  change x.2.1 + x.2.1 + x.2.2.2.2 * x.2.2.1 = 0 at ht
  have htwo : ∀ t : ZMod 2, t + t = 0 := by decide +kernel
  rwa [htwo, zero_add] at ht

private theorem commute_cross_equal (x y : L)
    (h : sixteenTwoTwoShearOuterMul x y = sixteenTwoTwoShearOuterMul y x) :
    x.2.2.2.2 * y.2.2.1 = y.2.2.2.2 * x.2.2.1 := by
  have ht := congrArg (fun z : L => z.2.1) h
  change x.2.1 + y.2.1 + x.2.2.2.2 * y.2.2.1 =
    y.2.1 + x.2.1 + y.2.2.2.2 * x.2.2.1 at ht
  rw [add_comm y.2.1 x.2.1] at ht
  exact add_left_cancel ht

private theorem binary_right_zero : ∀ a b : ZMod 2, a ≠ 0 → a * b = 0 → b = 0 := by
  decide +kernel

/-- Any pairwise commuting family of square-one labels lies over a common line. -/
theorem exists_sixteenTwoTwoShear_line {I : Type*} (x : I → L)
    (hsq : ∀ i, sixteenTwoTwoShearOuterMul (x i) (x i) = sixteenTwoTwoShearOuterOne)
    (hcomm : ∀ i j, sixteenTwoTwoShearOuterMul (x i) (x j) =
      sixteenTwoTwoShearOuterMul (x j) (x i)) :
    ∃ b : Bool, ∀ i, sixteenTwoTwoShearInactive b (x i) = 0 := by
  classical
  by_cases h : ∀ i, (x i).2.2.2.2 = 0
  · exact ⟨false, h⟩
  · obtain ⟨j, hj⟩ := not_forall.mp h
    have hw : (x j).2.2.1 = 0 := binary_right_zero _ _ hj (square_cross_zero (x j) (hsq j))
    refine ⟨true, fun i => ?_⟩
    have hc := commute_cross_equal (x j) (x i) (hcomm j i)
    rw [hw, mul_zero] at hc
    exact binary_right_zero _ _ hj hc

end Erdos1160
