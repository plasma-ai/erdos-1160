module

public import Erdos1160.OrderSixtySimpleOrNormalFive
public import Erdos1160.OrderSixtyNormalFive
public import Erdos1160.SimpleOrderSixty

/-!
# An upper bound at order sixty

A group of order sixty either has a normal Sylow five subgroup or is simple.
The first case is counted by complement actions. The second contributes
at most the alternating group on five letters.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

/-- There are at most twenty-nine isomorphism classes of groups of order sixty. -/
theorem g_sixty_le_twenty_nine : g 60 ≤ 29 := by
  classical
  let A := classesWith (HasNormalPrime 5) 60
  let B := classesWith (fun G => IsSimpleGroup G) 60
  have hsub : cls '' {G : FiniteGrp.{0} | Nat.card G = 60} ⊆ A ∪ B := by
    rintro _ ⟨G, hG, rfl⟩
    by_cases h : HasNormalPrime 5 G
    · exact Or.inl ⟨G, ⟨hG, h⟩, rfl⟩
    · exact Or.inr ⟨G, ⟨hG, isSimpleGroup_of_no_normal_five_of_card_sixty hG h⟩, rfl⟩
  have hA : A.ncard ≤ 28 := normal_five_sixty_classes_le
  have hB : B.ncard ≤ 1 := simple_order_sixty_classes_le
  have hfin : (A ∪ B).Finite :=
    (classesWith_finite (HasNormalPrime 5) 60).union (classesWith_finite (fun G => IsSimpleGroup G) 60)
  exact (Set.ncard_le_ncard hsub hfin).trans
    ((Set.ncard_union_le A B).trans (Nat.add_le_add hA hB))

end Erdos1160

/-- info: 'Erdos1160.g_sixty_le_twenty_nine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_sixty_le_twenty_nine
