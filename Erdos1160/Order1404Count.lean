module

public import Erdos1160.Order1404Sylow

import Erdos1160.Order1404Faithful
import Erdos1160.Order1404HallCount
import Erdos1160.Order1404NormalCounts

/-!
# Groups of order 1404

A faithful Sylow action gives a normal odd Hall subgroup. The other
branches have a normal subgroup of order thirteen, two, or four.
-/

@[expose] public section

namespace Erdos1160

/-- There are at most 5,175,012 isomorphism classes of groups of order 1404. -/
theorem order1404_le : g 1404 ≤ 5175012 := by
  let A := classesWith (HasNormalPrime 13) 1404
  let B := classesWith (HasNormalPrime 2) 1404
  let C := classesWith (fun G => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 4) 1404
  let D := classesWith (fun G => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 351) 1404
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 1404} ⊆ A ∪ (B ∪ (C ∪ D)) := by
    rintro _ ⟨G, hG, rfl⟩
    rcases order1404_sylow_cases G hG with h | h | h | h
    · exact Or.inl ⟨G, ⟨hG, h⟩, rfl⟩
    · exact Or.inr (Or.inl ⟨G, ⟨hG, h⟩, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨G, ⟨hG, h⟩, rfl⟩))
    · have hHall := order1404_normal_odd_hall_of_faithful_action G hG h
      exact Or.inr (Or.inr (Or.inr ⟨G, ⟨hG, hHall⟩, rfl⟩))
  calc
    _ ≤ (A ∪ (B ∪ (C ∪ D))).ncard := Set.ncard_le_ncard hcover
      ((classesWith_finite _ _).union ((classesWith_finite _ _).union
        ((classesWith_finite _ _).union (classesWith_finite _ _))))
    _ ≤ A.ncard + (B.ncard + (C.ncard + D.ncard)) :=
      (Set.ncard_union_le _ _).trans (Nat.add_le_add_left
        ((Set.ncard_union_le _ _).trans (Nat.add_le_add_left (Set.ncard_union_le _ _) _)) _)
    _ ≤ _ := Nat.add_le_add gWith_order1404_normal_thirteen_le
      (Nat.add_le_add gWith_order1404_normal_two_le
        (Nat.add_le_add gWith_order1404_normal_four_le gWith_order1404_normal_odd_le))

end Erdos1160

/-- info: 'Erdos1160.order1404_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1404_le
