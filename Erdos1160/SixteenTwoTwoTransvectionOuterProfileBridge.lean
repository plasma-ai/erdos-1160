module

public import Erdos1160.SixteenTwoTwoTransvectionOuterProfiles
public import Mathlib.Algebra.Group.Subgroup.Basic

import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.SplitIfs

/-!
# Subgroup ranges from the transvection profiles

An injective multiplication label identifies the image of each binary action
by its eight ordered words. Realized profiles therefore determine subgroups.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

private abbrev BinaryThree := Multiplicative (Fin 3 → ZMod 2)

private def basis (i : Fin 3) : BinaryThree :=
  Multiplicative.ofAdd (Pi.single i 1)

private def binaryWord (m : Fin 8) : BinaryThree :=
  ((if m.val.testBit 0 then basis 0 else 1) * (if m.val.testBit 1 then basis 1 else 1)) *
    (if m.val.testBit 2 then basis 2 else 1)

private theorem binaryWord_surjective : ∀ q : BinaryThree, ∃ m : Fin 8, binaryWord m = q := by
  decide +kernel

private theorem binary_mul_self : ∀ q : BinaryThree, q * q = 1 := by
  decide +kernel

private theorem range_matches_profile {G : Type*} [Group G]
    (label : G → SixteenTwoTwoOuterLabel) (hinj : Function.Injective label)
    (hone : label 1 = sixteenTwoTwoOuterOne)
    (hmul : ∀ a b, label (a * b) = sixteenTwoTwoOuterMul (label a) (label b))
    (φ : BinaryThree →* G) :
    ∃ i : Fin 38, ∀ x : G, x ∈ φ.range ↔ label x ∈ sixteenTwoTwoOuterProfile i := by
  let a (j : Fin 3) := label (φ (basis j))
  have hsq (j : Fin 3) : sixteenTwoTwoOuterMul (a j) (a j) = sixteenTwoTwoOuterOne := by
    simpa only [a, map_mul, hmul, map_one, hone] using
      congrArg (fun q : BinaryThree => label (φ q)) (binary_mul_self (basis j))
  have hcomm (j k : Fin 3) :
      sixteenTwoTwoOuterMul (a j) (a k) = sixteenTwoTwoOuterMul (a k) (a j) := by
    simpa only [a, map_mul, hmul] using
      congrArg (fun q : BinaryThree => label (φ q)) (mul_comm (basis j) (basis k))
  obtain ⟨i, hi⟩ := sixteenTwoTwo_outer_profile_cover (a 0) (a 1) (a 2)
    (hsq 0) (hsq 1) (hsq 2) (hcomm 0 1) (hcomm 0 2) (hcomm 1 2)
  have hword (m : Fin 8) :
      label (φ (binaryWord m)) = sixteenTwoTwoOuterWord (a 0) (a 1) (a 2) m := by
    unfold binaryWord sixteenTwoTwoOuterWord
    split_ifs <;> simp only [a, map_mul, hmul, map_one, hone]
  refine ⟨i, fun x => ?_⟩
  rw [← hi, Finset.mem_image]
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨m, rfl⟩ := binaryWord_surjective q
    exact ⟨m, Finset.mem_univ m, (hword m).symm⟩
  · rintro ⟨m, _, hm⟩
    exact ⟨binaryWord m, hinj ((hword m).trans hm)⟩

/-- An injective outer-coordinate label bounds all binary action ranges by
thirty-eight subgroups. -/
theorem exists_sixteenTwoTwo_outer_profile_ranges {G : Type*} [Group G]
    (label : G → SixteenTwoTwoOuterLabel) (hinj : Function.Injective label)
    (hone : label 1 = sixteenTwoTwoOuterOne)
    (hmul : ∀ a b, label (a * b) = sixteenTwoTwoOuterMul (label a) (label b)) :
    ∃ F : Fin 38 → Subgroup G,
      ∀ φ : Multiplicative (Fin 3 → ZMod 2) →* G, ∃ i, φ.range = F i := by
  classical
  let P (i : Fin 38) (H : Subgroup G) : Prop :=
    ∀ x : G, x ∈ H ↔ label x ∈ sixteenTwoTwoOuterProfile i
  let F (i : Fin 38) : Subgroup G :=
    if h : ∃ H : Subgroup G, P i H then Classical.choose h else ⊥
  refine ⟨F, fun φ => ?_⟩
  obtain ⟨i, hi⟩ := range_matches_profile label hinj hone hmul φ
  have he : ∃ H : Subgroup G, P i H := ⟨φ.range, hi⟩
  have hF : P i (F i) := by
    simpa only [F, dite_eq_left he] using Classical.choose_spec he
  refine ⟨i, ?_⟩
  ext x
  exact (hi x).trans (hF x).symm

end Erdos1160
