module

public import Erdos1160.Classes
import Erdos1160.AlternatingFiveCentralExtension
import Erdos1160.FifteenExtensionReduction
import Erdos1160.OrderTwoHundredFortyElementarySixteen
import Erdos1160.SolvableOrderTwoHundredForty
import Erdos1160.SymmetricFiveCentralExtension

/-!
# An upper bound for groups of order two hundred forty

The solvable classes are covered by groups with a normal prime-order subgroup
or a normal elementary abelian subgroup of order sixteen. The nonsolvable
classes have one of the two five-point groups as quotient.
-/

@[expose] public section

namespace Erdos1160

/-- There are at most 9,157 groups of order two hundred forty up to isomorphism. -/
theorem g_two_hundred_forty_le_9157 : g 240 ≤ 9157 := by
  have hsolv := solvable_two_hundred_forty_classes_le
  have h16 := gWith_normal_elementary_sixteen_two_hundred_forty_le
  change gWith HasNormalElementarySixteen 240 ≤ 45 at h16
  have hnonsolv := gWith_nonsolvable_two_pow_mul_fifteen_le_extension_counts 4
  change gWith (fun G => ¬ Group.IsSolvable G) 240 ≤
    gWith (ExtensionOfKernelOrder 4 (alternatingGroup (Fin 5))) 240 +
      gWith (ExtensionOfKernelOrder 2 (Equiv.Perm (Fin 5))) 240 at hnonsolv
  have hA5 := gWith_alternatingFive_extensionOfKernelOrder_four_le
  have hS5 := gWith_symmetricFive_extensionOfKernelOrder_two_le
  rw [g_eq_solvable_add_nonsolvable]
  omega

/-- The order-two-hundred-forty count fits in the comparison budget of 20,940. -/
theorem g_two_hundred_forty_le : g 240 ≤ 20940 :=
  g_two_hundred_forty_le_9157.trans (by decide)

/-- info: 'Erdos1160.g_two_hundred_forty_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_two_hundred_forty_le

end Erdos1160
