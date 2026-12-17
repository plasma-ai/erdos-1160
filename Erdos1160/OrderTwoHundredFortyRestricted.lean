module

public import Erdos1160.OrderTwoHundredForty
import Erdos1160.OrderTwoHundredFortyNormalThreeRestricted
import Erdos1160.OrderTwoHundredFortyNormalFiveRestricted
import Erdos1160.OrderTwoHundredFortyNormalThreeFive
import Erdos1160.Order240AlternatingFiveRelatorCount
import Erdos1160.OrderEightyTight
import Erdos1160.OrderSixtyNormalFive
import all Erdos1160.SolvableOrderTwoHundredForty
import Erdos1160.FifteenExtensionReduction
import Erdos1160.OrderTwoHundredFortyElementarySixteen
import Erdos1160.SymmetricFiveCentralExtension

/-!
# Refined subgroup and action counts at order 240
-/

@[expose] public section

namespace Erdos1160

private theorem solvable_order_two_hundred_forty_charged_le :
    gWith (fun G => Group.IsSolvable G) 240 ≤ 577 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let A := classesWith (fun G => HasNormalPrime 3 G ∧ ¬ HasNormalPrime 5 G) 240
  let B := classesWith (HasNormalPrime 5) 240
  let C := classesWith HasNormalElementarySixteen 240
  have hcover : classesWith (fun G => Group.IsSolvable G) 240 ⊆ (A ∪ B) ∪ C := by
    rintro _ ⟨G, ⟨hG, hsolv⟩, rfl⟩
    let : Group.IsSolvable G := hsolv
    rcases solvable_order_two_hundred_forty_cover G hG with h | h | h
    · by_cases h5 : HasNormalPrime 5 G
      · exact Or.inl (Or.inr ⟨G, ⟨hG, h5⟩, rfl⟩)
      · exact Or.inl (Or.inl ⟨G, ⟨hG, h, h5⟩, rfl⟩)
    · exact Or.inl (Or.inr ⟨G, ⟨hG, h⟩, rfl⟩)
    · exact Or.inr ⟨G, ⟨hG, h⟩, rfl⟩
  have hA : A.ncard ≤ 16 := gWith_order240_normal_three_nonnormal_five_le
  have hB : B.ncard ≤ 516 := by
    let B₁ := classesWith (fun G => HasNormalPrime 3 G ∧ HasNormalPrime 5 G) 240
    let B₂ := classesWith (fun G => HasNormalPrime 5 G ∧ ¬ HasNormalPrime 3 G) 240
    have hsub : B ⊆ B₁ ∪ B₂ := by
      rintro _ ⟨G, ⟨hG, h5⟩, rfl⟩
      by_cases h3 : HasNormalPrime 3 G
      · exact Or.inl ⟨G, ⟨hG, h3, h5⟩, rfl⟩
      · exact Or.inr ⟨G, ⟨hG, h5, h3⟩, rfl⟩
    exact (Set.ncard_le_ncard hsub ((classesWith_finite _ 240).union (classesWith_finite _ 240))).trans
      ((Set.ncard_union_le B₁ B₂).trans (Nat.add_le_add gWith_order240_normal_three_five_le
        gWith_order240_normal_five_nonnormal_three_le))
  have hC : C.ncard ≤ 45 := gWith_normal_elementary_sixteen_two_hundred_forty_le
  have hfin : ((A ∪ B) ∪ C).Finite :=
    ((classesWith_finite _ 240).union (classesWith_finite _ 240)).union (classesWith_finite _ 240)
  calc
    _ ≤ ((A ∪ B) ∪ C).ncard := Set.ncard_le_ncard hcover hfin
    _ ≤ (A ∪ B).ncard + C.ncard := Set.ncard_union_le _ _
    _ ≤ 577 := Nat.add_le_add ((Set.ncard_union_le A B).trans (Nat.add_le_add hA hB)) hC

/-- There are at most 713 isomorphism classes of groups of order 240. -/
theorem g_two_hundred_forty_le_713 : g 240 ≤ 713 := by
  have hsolv := solvable_order_two_hundred_forty_charged_le
  have hnonsolv := gWith_nonsolvable_two_pow_mul_fifteen_le_extension_counts 4
  change gWith (fun G => ¬ Group.IsSolvable G) 240 ≤
    gWith (ExtensionOfKernelOrder 4 (alternatingGroup (Fin 5))) 240 +
      gWith (ExtensionOfKernelOrder 2 (Equiv.Perm (Fin 5))) 240 at hnonsolv
  have hA5 := gWith_alternatingFive_extensionOfKernelOrder_four_le_128
  have hS5 := gWith_symmetricFive_extensionOfKernelOrder_two_le
  rw [g_eq_solvable_add_nonsolvable]
  omega

end Erdos1160

/-- info: 'Erdos1160.g_two_hundred_forty_le_713' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_two_hundred_forty_le_713
