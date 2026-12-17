module

public import Erdos1160.Order1024RankFourSixteenTwoTwoBudget
public import Erdos1160.SixteenTwoTwoPrimitiveActionTable

import Mathlib.Data.Fin.VecNotation

/-!
# Rank-four coverage by the three concrete marked references

The finite local conjugacy certificate gives the intrinsic group cover.
The class count needs the outer-action count for each reference.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

/-- The three explicit marked groups cover the rank-four mixed cyclic-sixteen class. -/
theorem rank_four_sixteenTwoTwo_explicit_marked_kernel_cover
    (P : FiniteGrp.{0}) (hP : Nat.card P = 1024)
    (hclass : RankFourSixteenTwoTwoNoncentralFrattini P) :
    ∃ i, SixteenTwoTwoMarkedKernelClass (sixteenTwoTwoMarkedReference i) P :=
  rank_four_sixteenTwoTwo_marked_kernel_cover sixteenTwoTwoMarkedReference
    sixteenTwoTwo_primitive_action_cover P hP hclass

/-- The three outer-action chart bounds imply the mixed cyclic-sixteen contribution. -/
theorem rank_four_sixteenTwoTwo_classes_le_of_explicit_reference_counts
    (counts : ∀ i, gWith (SixteenTwoTwoMarkedKernelClass (sixteenTwoTwoMarkedReference i)) 1024 ≤
      (![866 * 64 ^ 6, 618 * 32 ^ 6, 38 * 32 ^ 6] : Fin 3 → ℕ) i) :
    gWith RankFourSixteenTwoTwoNoncentralFrattini 1024 ≤ 60215441489920 :=
  rank_four_sixteenTwoTwo_classes_le_of_reference_counts
    sixteenTwoTwoMarkedReference sixteenTwoTwo_primitive_action_cover counts

end Erdos1160
