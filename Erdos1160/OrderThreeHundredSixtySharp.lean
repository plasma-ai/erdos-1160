module

public import Erdos1160.OrderThreeHundredSixtyAlternatingCount
public import Erdos1160.OrderThreeHundredSixtySolvableNormalCount
import Erdos1160.OrderThreeHundredSixtyRadicalFree

/-!
# The order-360 count from even permutation models and smaller quotients
-/

@[expose] public section

namespace Erdos1160

/-- The class counts of the two families give the order-360 bound. -/
theorem g_three_hundred_sixty_le_285194 : g 360 ≤ 285194 := by
  let A := classesWith (fun G : FiniteGrp.{0} => IsSimpleGroup G) 360
  let B := classesWith (fun G : FiniteGrp.{0} =>
    ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ Group.IsSolvable N) 360
  have hsub : cls '' {G : FiniteGrp.{0} | Nat.card G = 360} ⊆ A ∪ B := by
    rintro _ ⟨G, hG, rfl⟩
    rcases order_three_hundred_sixty_simple_or_normal_solvable hG with h | h
    · exact Or.inl ⟨G, ⟨hG, h⟩, rfl⟩
    · exact Or.inr ⟨G, ⟨hG, h⟩, rfl⟩
  calc
    g 360 ≤ (A ∪ B).ncard :=
      Set.ncard_le_ncard hsub ((classesWith_finite _ _).union (classesWith_finite _ _))
    _ ≤ A.ncard + B.ncard := Set.ncard_union_le _ _
    _ ≤ 252000 + 33194 := Nat.add_le_add order_three_hundred_sixty_simple_classes_le_252000
      gWith_nontrivial_solvable_normal_order_three_hundred_sixty_le_33194
    _ = 285194 := rfl

end Erdos1160

/--
info: 'Erdos1160.g_three_hundred_sixty_le_285194' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_three_hundred_sixty_le_285194
