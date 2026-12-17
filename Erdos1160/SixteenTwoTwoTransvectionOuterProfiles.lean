module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Basic
public import Erdos1160.SixteenTwoTwoTransvectionOuterCoordinates

import Mathlib.Tactic.FinCases

/-!
# Elementary action profiles for the transvection reference

The first coordinate labels the odd unit `2s + 1` modulo thirty-two. The
remaining coordinates record the two binary parameters of the outer action.
The elementary profiles lie over one of the three binary lines.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

private def lineGenerator (i : Fin 3) : SixteenTwoTwoOuterLabel :=
  ![(0, 1, 0), (0, 0, 1), (3, 1, 1)] i

private def lineValue (i : Fin 3) (m : Fin 8) : SixteenTwoTwoOuterLabel :=
  sixteenTwoTwoOuterWord (15, 0, 0) (8, 0, 0) (lineGenerator i) m

private def basisMasks (i : Fin 16) : Fin 8 × Fin 8 × Fin 8 :=
  ![(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (1, 2, 0), (4, 0, 0),
    (5, 0, 0), (6, 0, 0), (7, 0, 0), (1, 4, 0), (1, 6, 0), (2, 4, 0),
    (2, 5, 0), (3, 4, 0), (3, 5, 0), (1, 2, 4)] i

private def profileIndex (i : Fin 38) : Fin 3 × Fin 16 :=
  if i.val < 16 then (0, Fin.ofNat 16 i.val)
  else if i.val < 27 then (1, Fin.ofNat 16 (i.val - 11))
  else (2, Fin.ofNat 16 (i.val - 22))

private def profileValue (i : Fin 38) : Fin 8 → SixteenTwoTwoOuterLabel :=
  let p := profileIndex i
  let m := basisMasks p.2
  sixteenTwoTwoOuterWord (lineValue p.1 m.1) (lineValue p.1 m.2.1) (lineValue p.1 m.2.2)

/-- The thirty-eight profiles give the word sets for commuting involutions.
The five profiles in the common binary plane are included with the first line. -/
@[no_expose] def sixteenTwoTwoOuterProfile (i : Fin 38) : Finset SixteenTwoTwoOuterLabel :=
  Finset.univ.image (profileValue i)

private def supportLe (f g : Fin 8 → SixteenTwoTwoOuterLabel) : Bool :=
  (List.finRange 8).all fun m => (List.finRange 8).any fun n => decide (f m = g n)

private theorem image_subset_of_supportLe {f g : Fin 8 → SixteenTwoTwoOuterLabel}
    (h : supportLe f g = true) : Finset.univ.image f ⊆ Finset.univ.image g := by
  unfold supportLe at h
  intro z hz
  obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨n, _, hn⟩ := List.any_eq_true.mp ((List.all_eq_true.mp h) m (List.mem_finRange m))
  exact Finset.mem_image.mpr ⟨n, Finset.mem_univ n, (of_decide_eq_true hn).symm⟩

private def involutionLabel (i : Fin 16) : SixteenTwoTwoOuterLabel :=
  let w : ZMod 2 := (i.val / 8 : ℕ)
  let e : ZMod 2 := (i.val / 4 : ℕ)
  let j := Fin.ofNat 4 i.val
  (if w = 1 ∧ e = 1 then ![3, 4, 11, 12] j else ![0, 7, 8, 15] j, w, e)

private theorem involutionLabel_cover : ∀ a : SixteenTwoTwoOuterLabel,
    sixteenTwoTwoOuterMul a a = sixteenTwoTwoOuterOne →
      ∃ i : Fin 16, involutionLabel i = a := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem involution_triple_cover :
    ∀ (i j k : Fin 16),
      sixteenTwoTwoOuterMul (involutionLabel i) (involutionLabel j) =
        sixteenTwoTwoOuterMul (involutionLabel j) (involutionLabel i) →
      sixteenTwoTwoOuterMul (involutionLabel i) (involutionLabel k) =
        sixteenTwoTwoOuterMul (involutionLabel k) (involutionLabel i) →
      sixteenTwoTwoOuterMul (involutionLabel j) (involutionLabel k) =
        sixteenTwoTwoOuterMul (involutionLabel k) (involutionLabel j) →
      ∃ l : Fin 38,
        let words := sixteenTwoTwoOuterWord (involutionLabel i) (involutionLabel j) (involutionLabel k)
        supportLe words (profileValue l) = true ∧ supportLe (profileValue l) words = true := by
  intro i
  fin_cases i <;> decide +kernel

/-- The eight ordered words in a commuting involutive triple give one of the
thirty-eight profiles. The triple may contain identity entries. -/
theorem sixteenTwoTwo_outer_profile_cover (a b c : SixteenTwoTwoOuterLabel)
    (ha : sixteenTwoTwoOuterMul a a = sixteenTwoTwoOuterOne)
    (hb : sixteenTwoTwoOuterMul b b = sixteenTwoTwoOuterOne)
    (hc : sixteenTwoTwoOuterMul c c = sixteenTwoTwoOuterOne)
    (hab : sixteenTwoTwoOuterMul a b = sixteenTwoTwoOuterMul b a)
    (hac : sixteenTwoTwoOuterMul a c = sixteenTwoTwoOuterMul c a)
    (hbc : sixteenTwoTwoOuterMul b c = sixteenTwoTwoOuterMul c b) :
    ∃ i : Fin 38, Finset.univ.image (sixteenTwoTwoOuterWord a b c) =
      sixteenTwoTwoOuterProfile i := by
  obtain ⟨i, rfl⟩ := involutionLabel_cover a ha
  obtain ⟨j, rfl⟩ := involutionLabel_cover b hb
  obtain ⟨k, rfl⟩ := involutionLabel_cover c hc
  obtain ⟨l, hforward, hbackward⟩ := involution_triple_cover i j k hab hac hbc
  exact ⟨l, Finset.Subset.antisymm (image_subset_of_supportLe hforward)
    (image_subset_of_supportLe hbackward)⟩

end Erdos1160
