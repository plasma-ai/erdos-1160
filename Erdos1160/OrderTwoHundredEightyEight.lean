module

public import Erdos1160.Definitions
import Erdos1160.OrderTwoHundredEightyEightElementaryKernel
import Erdos1160.OrderTwoHundredEightyEightNormalNine
import Erdos1160.OrderTwoHundredEightyEightNormalThree
import Erdos1160.OrderTwoHundredEightyEightNormalTwo
import Erdos1160.OrderTwoHundredEightyEightSylow

/-!
# An upper bound for the number of groups of order 288

The normal Sylow two family, the normal odd subgroup families, and the
elementary abelian kernel family cover all groups of this order.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

/-- At most 1,013,566 isomorphism classes of groups have order 288. -/
theorem g_two_hundred_eighty_eight_le : g 288 ≤ 1013566 := by
  let A := classesWith HasNormalSylowTwo 288
  let B := classesWith HasNormalThree 288
  let C := classesWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 9) 288
  let D := classesWith (fun G : FiniteGrp.{0} => ∃ K : Subgroup G, ∃ _ : K.Normal,
    Nonempty (K ≃* Multiplicative (Fin 4 → ZMod 2)) ∧ Nat.card (G ⧸ K) = 18) 288
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 288} ⊆ A ∪ (B ∪ (C ∪ D)) := by
    rintro _ ⟨G, hG, rfl⟩
    rcases order_two_hundred_eighty_eight_normal_cases G hG with h | h | h | h
    · exact Or.inl ⟨G, ⟨hG, h⟩, rfl⟩
    · exact Or.inr (Or.inl ⟨G, ⟨hG, h⟩, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨G, ⟨hG, h⟩, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨G, ⟨hG, h⟩, rfl⟩))
  have hfin : (A ∪ (B ∪ (C ∪ D))).Finite :=
    (classesWith_finite _ _).union ((classesWith_finite _ _).union
      ((classesWith_finite _ _).union (classesWith_finite _ _)))
  have hA : A.ncard ≤ 15390 := normal_sylow_two_two_hundred_eighty_eight_classes_le
  have hB : B.ncard ≤ 51744 := gWith_normal_three_two_hundred_eighty_eight_le
  have hC : C.ncard ≤ 531712 := gWith_normal_nine_two_hundred_eighty_eight_le
  have hD : D.ncard ≤ 414720 := gWith_order_two_hundred_eighty_eight_elementary_kernel_le
  have hCD := Set.ncard_union_le C D
  have hBCD := Set.ncard_union_le B (C ∪ D)
  have hABCD := Set.ncard_union_le A (B ∪ (C ∪ D))
  exact (Set.ncard_le_ncard hcover hfin).trans (by omega)

/-- info: 'Erdos1160.g_two_hundred_eighty_eight_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_two_hundred_eighty_eight_le

end Erdos1160
