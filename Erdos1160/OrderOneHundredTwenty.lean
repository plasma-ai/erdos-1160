module

public import Erdos1160.AlternatingFiveCentralExtension
public import Erdos1160.FifteenExtensionReduction
public import Erdos1160.SolvableOrderOneTwenty
public import Erdos1160.TrivialExtension

/-!
# An upper bound at order one hundred twenty

The solvable classes have a normal Sylow five subgroup. The nonsolvable
classes extend one of the two five-point groups by a kernel of order one
or two.
-/

@[expose] public section

open Equiv

namespace Erdos1160

/-- At most 297 isomorphism classes of groups have order one hundred twenty. -/
theorem g_one_hundred_twenty_le_two_hundred_ninety_seven : g 120 ≤ 297 := by
  have hsplit := g_eq_solvable_add_nonsolvable 120
  have hsolv := solvable_one_twenty_classes_le
  have hcount := gWith_nonsolvable_two_pow_mul_fifteen_le_extension_counts 3
  change gWith (fun E => ¬ Group.IsSolvable E) 120 ≤
    gWith (ExtensionOfKernelOrder 2 (alternatingGroup (Fin 5))) 120 +
    gWith (ExtensionOfKernelOrder 1 (Perm (Fin 5))) 120 at hcount
  have hA := gWith_alternatingFive_extensionOfKernelOrder_two_le
  have hS := gWith_extensionOfKernelOrder_one_le (Perm (Fin 5)) 120
  omega

/-- info: 'Erdos1160.g_one_hundred_twenty_le_two_hundred_ninety_seven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_one_hundred_twenty_le_two_hundred_ninety_seven

end Erdos1160
