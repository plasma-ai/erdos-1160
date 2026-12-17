module

public import Erdos1160.OrderFourHundredEightyElementarySixteen
public import Erdos1160.OrderFourHundredEightyNormalPrime
public import Erdos1160.OrderFourHundredEightyNormalTwo
public import Erdos1160.SolvableOrderFourHundredEighty

/-!
# Counting the solvable groups of order 480

Three normal Sylow families and one elementary abelian kernel family
cover the solvable classes.
-/

@[expose] public section

namespace Erdos1160

/-- At most 3,396,179 solvable groups of order 480 exist up to isomorphism. -/
theorem solvable_four_hundred_eighty_classes_le :
    gWith (fun G => Group.IsSolvable G) 480 ≤ 3396179 := by
  let X₃ := classesWith (HasNormalPrime 3) 480
  let X₅ := classesWith (HasNormalPrime 5) 480
  let X₂ := classesWith HasNormalSylowTwo 480
  let X₁₆ := classesWith HasNormalElementarySixteen 480
  have hcover : classesWith (fun G => Group.IsSolvable G) 480 ⊆
      X₃ ∪ (X₅ ∪ (X₂ ∪ X₁₆)) := by
    rintro _ ⟨G, ⟨hG, hsolv⟩, rfl⟩
    let : Group.IsSolvable G := hsolv
    rcases solvable_order_four_hundred_eighty_cover G hG with h | h | h | h
    · exact Or.inl ⟨G, ⟨hG, h⟩, rfl⟩
    · exact Or.inr (Or.inl ⟨G, ⟨hG, h⟩, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨G, ⟨hG, h⟩, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨G, ⟨hG, h⟩, rfl⟩))
  have hfin : (X₃ ∪ (X₅ ∪ (X₂ ∪ X₁₆))).Finite :=
    (classesWith_finite _ _).union ((classesWith_finite _ _).union
      ((classesWith_finite _ _).union (classesWith_finite _ _)))
  have h₃ : X₃.ncard ≤ 175040 := gWith_normal_three_four_hundred_eighty_le
  have h₅ : X₅.ncard ≤ 51744 := gWith_normal_five_four_hundred_eighty_le
  have h₂ : X₂.ncard ≤ 4275 := normal_sylow_two_four_hundred_eighty_classes_le
  have h₁₆ : X₁₆.ncard ≤ 3165120 := gWith_normal_elementary_sixteen_four_hundred_eighty_le
  calc
    _ ≤ (X₃ ∪ (X₅ ∪ (X₂ ∪ X₁₆))).ncard := Set.ncard_le_ncard hcover hfin
    _ ≤ X₃.ncard + (X₅.ncard + (X₂.ncard + X₁₆.ncard)) :=
      (Set.ncard_union_le _ _).trans (Nat.add_le_add_left
        ((Set.ncard_union_le _ _).trans (Nat.add_le_add_left (Set.ncard_union_le _ _) _)) _)
    _ ≤ _ := Nat.add_le_add h₃ (Nat.add_le_add h₅ (Nat.add_le_add h₂ h₁₆))

/-- info: 'Erdos1160.solvable_four_hundred_eighty_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms solvable_four_hundred_eighty_classes_le

end Erdos1160
