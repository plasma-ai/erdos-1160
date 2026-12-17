module

public import Erdos1160.OrderOneHundredFortyFourSylow
public import Erdos1160.OrderOneHundredFortyFourNormalNine
public import Erdos1160.OrderOneHundredFortyFourNormalTwo
public import Erdos1160.OrderThreeExtensionCount
import Erdos1160.OrderThreeExtensionTransfer
import Erdos1160.OrderThreeSection

/-!
# An upper bound for groups of order 144

Groups of this order have a normal Sylow two subgroup or a normal subgroup
of order three or nine. The order-three family is counted by a quotient
action and the cube of a lift of a Sylow three generator.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

/-- At most 3024 group classes of order 144 have a normal subgroup of order three. -/
theorem normal_three_one_hundred_forty_four_classes_le : gWith HasNormalThree 144 ≤ 3024 := by
  apply normal_three_one_hundred_forty_four_le_of_fixed_quotient
  intro Q hQ
  obtain ⟨z, hz, hi, hrestr⟩ := exists_order_three_action_restriction_of_card_forty_eight Q hQ
  apply gWith_order_three_extensions_le_of_codes Q hQ (fun _ S => S.orderThreeCube z)
  intro E E' S T ha hc
  exact GroupExtension.Section.mulEquiv_of_same_action_and_data_on_subgroup
    (S.orderThreeSection z) (T.orderThreeSection z)
    (S.orderThreeSection_one hz) (T.orderThreeSection_one hz)
    S.quotientActionOfCommKernel S.conjAct_eq_quotientActionOfCommKernel_comp
    (by rw [ha]; exact T.conjAct_eq_quotientActionOfCommKernel_comp)
    (Subgroup.zpowers z) (hrestr _) (by rw [hi]; decide)
    (GroupExtension.orderThreeSection_factorSet_eq_of_cube_eq S T hz hc)

/-- At most 17292 isomorphism classes of groups have order 144. -/
theorem g_one_hundred_forty_four_le : g 144 ≤ 17292 := by
  let A := classesWith HasNormalSylowTwo 144
  let B := classesWith HasNormalThree 144
  let C := classesWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 9) 144
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 144} ⊆ A ∪ (B ∪ C) := by
    rintro _ ⟨G, hG, rfl⟩
    rcases order_one_hundred_forty_four_normal_sylow_or_three G hG with h | h | h
    · exact Or.inl ⟨G, ⟨hG, h⟩, rfl⟩
    · exact Or.inr (Or.inl ⟨G, ⟨hG, h⟩, rfl⟩)
    · exact Or.inr (Or.inr ⟨G, ⟨hG, h⟩, rfl⟩)
  have hfin : (A ∪ (B ∪ C)).Finite :=
    (classesWith_finite _ _).union ((classesWith_finite _ _).union (classesWith_finite _ _))
  calc
    _ ≤ (A ∪ (B ∪ C)).ncard := Set.ncard_le_ncard hcover hfin
    _ ≤ A.ncard + (B ∪ C).ncard := Set.ncard_union_le _ _
    _ ≤ A.ncard + (B.ncard + C.ncard) := Nat.add_le_add_left (Set.ncard_union_le _ _) _
    _ ≤ 17292 := Nat.add_le_add normal_sylow_two_one_hundred_forty_four_classes_le
      (Nat.add_le_add normal_three_one_hundred_forty_four_classes_le gWith_normal_nine_one_hundred_forty_four_le)

/-- info: 'Erdos1160.g_one_hundred_forty_four_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_one_hundred_forty_four_le

end Erdos1160
