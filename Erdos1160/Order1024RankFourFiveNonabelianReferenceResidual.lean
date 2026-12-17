module

public import Erdos1160.SixteenTwoTwoSecondReferenceCount
public import Erdos1160.SixteenTwoTwoThirdReferenceCount

import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Data.Fin.VecNotation

/-!
# Order 1024 after the two nonabelian reference counts

The shear and transvection reference classes each have a fixed outer-image
budget. Removing their union leaves a smaller order-1024 allowance.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

/-- The rank-four and rank-five classes left after both nonabelian references. -/
def Order1024RankFourFiveNonabelianReferenceResidual (P : FiniteGrp.{0}) : Prop :=
  Order1024RankFourFiveMixedThirtyTwoResidual P ∧
    ¬ SixteenTwoTwoMarkedKernelClass (sixteenTwoTwoMarkedReference 1) P ∧
    ¬ SixteenTwoTwoMarkedKernelClass (sixteenTwoTwoMarkedReference 2) P

/-- The remaining classes and the two nonabelian reference counts give
the preceding order-1024 residual bound. -/
theorem order1024_mixed_thirty_two_residual_le_of_nonabelian_reference_residual
    (hrest : gWith Order1024RankFourFiveNonabelianReferenceResidual 1024 ≤ 18510148359083958) :
    gWith Order1024RankFourFiveMixedThirtyTwoResidual 1024 ≤ 18510852733720502 := by
  let F : Fin 3 → FiniteGrp.{0} → Prop :=
    ![SixteenTwoTwoMarkedKernelClass (sixteenTwoTwoMarkedReference 1),
      SixteenTwoTwoMarkedKernelClass (sixteenTwoTwoMarkedReference 2),
      Order1024RankFourFiveNonabelianReferenceResidual]
  have h := Higman.gWith_le_sum_of_order_cover F (n := 1024)
    (P := Order1024RankFourFiveMixedThirtyTwoResidual) (by
      intro P _ hp
      by_cases hs : SixteenTwoTwoMarkedKernelClass (sixteenTwoTwoMarkedReference 1) P
      · exact ⟨0, hs⟩
      by_cases ht : SixteenTwoTwoMarkedKernelClass (sixteenTwoTwoMarkedReference 2) P
      · exact ⟨1, ht⟩
      · exact ⟨2, hp, hs, ht⟩)
  simp only [F, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
  exact h.trans ((Nat.add_le_add sixteenTwoTwo_second_reference_classes_le
    (Nat.add_le_add sixteenTwoTwo_third_reference_classes_le hrest)).trans_eq (by decide +kernel))

end Erdos1160

/--
info: 'Erdos1160.order1024_mixed_thirty_two_residual_le_of_nonabelian_reference_residual' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1024_mixed_thirty_two_residual_le_of_nonabelian_reference_residual
