module

public import Erdos1160.OrderNinetySix
public import Erdos1160.OrderNinetySixNormalThree
public import Erdos1160.OrderNinetySixNormalTwo
public import Erdos1160.OrderNinetySixSymmetricFour
public import Erdos1160.OrderOneTwentyEightInvolutionLower

/-!
# The comparison of orders ninety-six and one hundred twenty-eight

The normal Sylow families contribute at most 381 and 116 classes. The two
remaining families contribute at most forty and two classes, respectively.
-/

@[expose] public section

open Equiv

namespace Erdos1160

/-- At most 539 isomorphism classes of groups have order ninety-six. -/
theorem g_ninety_six_le_five_hundred_thirty_nine : g 96 ≤ 539 := by
  have h := g_ninety_six_le_sylow_counts
  have hthree := normal_three_ninety_six_classes_le
  have htwo := normal_sylow_two_nonnormal_three_ninety_six_classes_le
  have h32 := g_thirty_two_le_ninety_five
  have hhigh := g_thirty_two_rank_ge_four_le_seven
  have hsym := gWith_symmetric_four_kernel_four_le_forty
  omega

/-- There are at least as many groups of order 128 as of order 96. -/
theorem g_ninety_six_le_g_one_twenty_eight : g 96 ≤ g 128 :=
  g_ninety_six_le_five_hundred_thirty_nine.trans
    ((by decide : 539 ≤ 542).trans Higman.five_hundred_forty_two_le_g_one_twenty_eight)

/-- info: 'Erdos1160.g_ninety_six_le_g_one_twenty_eight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_ninety_six_le_g_one_twenty_eight

end Erdos1160
