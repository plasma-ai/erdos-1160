module

public import Erdos1160.OrderOneThousandOneHundredSeventySixNormalFortyNine
public import Erdos1160.OrderOneThousandOneHundredSeventySixNormalSeven
public import Erdos1160.OrderOneThousandOneHundredSeventySixSylow

/-!
# Groups of order 1176
-/

@[expose] public section

namespace Erdos1160

/-- There are at most 2,378,405,568 isomorphism classes of groups of order 1176. -/
theorem g_one_thousand_one_hundred_seventy_six_le : g 1176 ≤ 2378405568 := by
  let A := classesWith (HasNormalPrime 7) 1176
  let B := classesWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 49) 1176
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 1176} ⊆ A ∪ B := by
    rintro _ ⟨G, hG, rfl⟩
    obtain ⟨N, hN, h | h⟩ := exists_normal_seven_or_forty_nine_of_card_one_thousand_one_hundred_seventy_six hG
    · exact Or.inl ⟨G, ⟨hG, N, hN, h⟩, rfl⟩
    · exact Or.inr ⟨G, ⟨hG, N, hN, h⟩, rfl⟩
  calc
    _ ≤ (A ∪ B).ncard := Set.ncard_le_ncard hcover
      ((classesWith_finite _ _).union (classesWith_finite _ _))
    _ ≤ A.ncard + B.ncard := Set.ncard_union_le _ _
    _ ≤ _ := Nat.add_le_add gWith_normal_seven_order_one_thousand_one_hundred_seventy_six_le
      gWith_normal_forty_nine_order_one_thousand_one_hundred_seventy_six_le

/--
info: 'Erdos1160.g_one_thousand_one_hundred_seventy_six_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms g_one_thousand_one_hundred_seventy_six_le

end Erdos1160
