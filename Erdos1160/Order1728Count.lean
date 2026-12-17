module

public import Erdos1160.Order1728NormalNine
public import Erdos1160.Order1728NormalSylow
public import Erdos1160.Order1728NormalThree
public import Erdos1160.Order1728Structure
public import Erdos1160.OrderFiveHundredSeventySix

/-!
# An upper bound for the group count at order 1728
-/

@[expose] public section

namespace Erdos1160

/-- There are at most 8,379,380,230,428 isomorphism classes of groups of order 1728. -/
theorem g_order1728_le : g 1728 ≤ 8379380230428 := by
  let A := classesWith HasNormalSylowTwo 1728
  let B := classesWith HasNormalThree 1728
  let C := classesWith (fun G => (∃ K : Subgroup G, K.Normal ∧ Nat.card K = 9) ∧ ¬ HasNormalThree G) 1728
  let D := classesWith HasNormalOrderTwentySeven 1728
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 1728} ⊆ (A ∪ B) ∪ (C ∪ D) := by
    rintro _ ⟨G, hG, rfl⟩
    by_cases htwo : HasNormalSylowTwo G
    · exact Or.inl (Or.inl ⟨G, ⟨hG, htwo⟩, rfl⟩)
    by_cases hthree : HasNormalThree G
    · exact Or.inl (Or.inr ⟨G, ⟨hG, hthree⟩, rfl⟩)
    obtain ⟨L, hL, hLcard | hLcard | hLcard⟩ := exists_normal_three_subgroup_of_card_two_pow_mul_twenty_seven G (a := 6) hG (by decide) htwo
    · exact (hthree ⟨L, hL, hLcard⟩).elim
    · exact Or.inr (Or.inl ⟨G, ⟨hG, ⟨L, hL, hLcard⟩, hthree⟩, rfl⟩)
    · exact Or.inr (Or.inr ⟨G, ⟨hG, L, hL, hLcard⟩, rfl⟩)
  have hfin : ((A ∪ B) ∪ (C ∪ D)).Finite :=
    ((classesWith_finite _ _).union (classesWith_finite _ _)).union
      ((classesWith_finite _ _).union (classesWith_finite _ _))
  have hB : B.ncard ≤ 2445146362368 :=
    order1728_normal_three_le.trans (Nat.mul_le_mul_left _ g_order576_le)
  calc
    g 1728 ≤ ((A ∪ B) ∪ (C ∪ D)).ncard := Set.ncard_le_ncard hcover hfin
    _ ≤ (A ∪ B).ncard + (C ∪ D).ncard := Set.ncard_union_le _ _
    _ ≤ (A.ncard + B.ncard) + (C.ncard + D.ncard) :=
      Nat.add_le_add (Set.ncard_union_le _ _) (Set.ncard_union_le _ _)
    _ ≤ _ := Nat.add_le_add (Nat.add_le_add order1728_normal_two_le hB)
      (Nat.add_le_add order1728_normal_nine_le order1728_normal_twenty_seven_le)

end Erdos1160

/-- info: 'Erdos1160.g_order1728_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_order1728_le
