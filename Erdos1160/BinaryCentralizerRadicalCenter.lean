module

public import Erdos1160.BinaryCentralizerOddRadicalKernel
import Mathlib.GroupTheory.Subgroup.Center

/-! # The solvable radical of the centralizer action kernel -/

@[expose] public section

namespace Erdos1160

private theorem radical_and_center_eq_center_of_centralizer {Q : Type*} [Group Q] [Finite Q]
    (H : Subgroup Q)
    (hrad : let C := Subgroup.centralizer (H : Set Q); (solvableRadical C).map C.subtype ≤ H) :
    let C := Subgroup.centralizer (H : Set Q)
    (solvableRadical C).map C.subtype = (Subgroup.center H).map H.subtype ∧
      (Subgroup.center C).map C.subtype = (Subgroup.center H).map H.subtype := by
  let C := Subgroup.centralizer (H : Set Q)
  let Z := (Subgroup.center H).map H.subtype
  let D := (solvableRadical C).map C.subtype
  let ZC := (Subgroup.center C).map C.subtype
  have hDZ : D ≤ Z := by
    rintro _ ⟨a, ha, rfl⟩
    let u : H := ⟨a, hrad ⟨a, ha, rfl⟩⟩
    refine ⟨u, Subgroup.mem_center_iff.mpr ?_, rfl⟩
    intro t
    apply Subtype.ext
    exact Subgroup.mem_centralizer_iff.mp a.property t t.property
  have hZZC : Z ≤ ZC := by
    rintro _ ⟨z, hz, rfl⟩
    have hzC : (z : Q) ∈ C := by
      apply Subgroup.mem_centralizer_iff.mpr
      intro h hh
      exact congrArg Subtype.val (Subgroup.mem_center_iff.mp hz ⟨h, hh⟩)
    let u : C := ⟨z, hzC⟩
    refine ⟨u, Subgroup.mem_center_iff.mpr ?_, rfl⟩
    intro t
    apply Subtype.ext
    exact (Subgroup.mem_centralizer_iff.mp t.property z z.property).symm
  have hZCD : ZC ≤ D := Subgroup.map_mono (le_solvableRadical (Subgroup.center C))
  exact ⟨le_antisymm hDZ (hZZC.trans hZCD), le_antisymm (hZCD.trans hDZ) hZZC⟩

/-- The characteristic odd subgroup has center equal to both the center and the solvable
radical of its centralizer, with all subgroups viewed in the canonical centralizer image. -/
theorem exists_binaryCoreCentralizer_radical_kernel_eq_center {G : Type} [Group G] [Finite G]
    (P : Sylow 2 G) :
    let W := binaryCoreCentralizerImage P
    ∃ H : Subgroup W, H.Characteristic ∧ H ≤ solvableRadical W ∧ Odd (Nat.card H) ∧
      let C := Subgroup.centralizer (H : Set W)
      (solvableRadical C).map C.subtype = (Subgroup.center H).map H.subtype ∧
        (Subgroup.center C).map C.subtype = (Subgroup.center H).map H.subtype := by
  obtain ⟨H, hchar, hrad, ho, hC, _⟩ := exists_binaryCoreCentralizer_odd_radical_kernel P
  exact ⟨H, hchar, hrad, ho, radical_and_center_eq_center_of_centralizer H hC⟩

end Erdos1160

/-- info: 'Erdos1160.exists_binaryCoreCentralizer_radical_kernel_eq_center' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_binaryCoreCentralizer_radical_kernel_eq_center
