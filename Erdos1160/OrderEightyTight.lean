module

public import Erdos1160.Definitions
import Erdos1160.OrderEightyNormalFive
import Erdos1160.OrderEightyNormalTwoTight
import Erdos1160.OrderEightySylow
import Erdos1160.OrderSixteenQuaternaryChart

/-!
# A sharper upper bound at order eighty

Binary and onto characters give 51 models with a normal Sylow five
subgroup. Groups without normal Sylow five form at most one class.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

/-- At most fifty-two isomorphism classes of groups have order eighty. -/
theorem g_eighty_le_fifty_two : g 80 ≤ 52 := by
  let A := classesWith (HasNormalPrime 5) 80
  let B := classesWith (fun G => HasNormalSylowTwo G ∧ ¬ HasNormalPrime 5 G) 80
  have hCover : cls '' {G : FiniteGrp.{0} | Nat.card G = 80} ⊆ A ∪ B := by
    rintro _ ⟨G, hG, rfl⟩
    by_cases h5 : HasNormalPrime 5 G
    · exact Or.inl ⟨G, ⟨hG, h5⟩, rfl⟩
    · have h2 := (order_eighty_has_normal_sylow G hG).resolve_left h5
      exact Or.inr ⟨G, ⟨hG, h2, h5⟩, rfl⟩
  have hA : A.ncard ≤ 51 := normal_five_eighty_classes_le_of_onto_cover
    (fun j => FiniteGrp.of (OrderSixteenMarkedRep (orderSixteenQuaternaryGroupId j)))
    orderSixteenQuaternaryCharacter order_sixteen_onto_quaternary_marked_cover
  have hB : B.ncard ≤ 1 := normal_sylow_two_non_normal_five_eighty_classes_le_one
  calc
    g 80 ≤ (A ∪ B).ncard := Set.ncard_le_ncard hCover
      ((classesWith_finite _ 80).union (classesWith_finite _ 80))
    _ ≤ A.ncard + B.ncard := Set.ncard_union_le _ _
    _ ≤ 52 := Nat.add_le_add hA hB

end Erdos1160

/-- info: 'Erdos1160.g_eighty_le_fifty_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_eighty_le_fifty_two
