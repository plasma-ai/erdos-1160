module

public import Erdos1160.OrderOneHundredFortyFour
import Erdos1160.OrderFourHundredThirtyTwoNineQuotient
import Erdos1160.OrderFourHundredThirtyTwoRelatorSign

/-!
# Groups of order 432 with a normal cyclic subgroup of order three

The quotient has order 144. Its normal subgroup determines which extension
estimate to use.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

/-- At most 1701408 groups of order 432 have a normal subgroup of order three, up to isomorphism. -/
theorem normal_three_four_hundred_thirty_two_classes_le :
    gWith HasNormalThree 432 ≤ 1701408 := by
  let Nine (Q : FiniteGrp.{0}) := ∃ P : Subgroup Q, P.Normal ∧ Nat.card P = 9
  let Y (P : FiniteGrp.{0} → Prop) (E : FiniteGrp.{0}) :=
    ∃ Q : FiniteGrp.{0}, Nat.card Q = 144 ∧ P Q ∧ ExtensionOfKernelOrder 3 Q E
  let A := classesWith (Y HasNormalSylowTwo) 432
  let B := classesWith (Y HasNormalThree) 432
  let C := classesWith (Y Nine) 432
  have hcover : classesWith HasNormalThree 432 ⊆ A ∪ (B ∪ C) := by
    rintro _ ⟨E, ⟨hE, N, hn, hN⟩, rfl⟩
    let : N.Normal := hn
    let Q := FiniteGrp.of (E ⧸ N)
    have hQ : Nat.card Q = 144 := by
      change Nat.card (E ⧸ N) = 144
      rw [← N.index_eq_card, N.index_eq_card_div, hE, hN]
    have hS : ExtensionOfKernelOrder 3 Q E :=
      hN ▸ extensionOfKernelOrder_of_quotient N (MulEquiv.refl _)
    rcases order_one_hundred_forty_four_normal_sylow_or_three Q hQ with h | h | h
    · exact Or.inl ⟨E, ⟨hE, Q, hQ, h, hS⟩, rfl⟩
    · exact Or.inr (Or.inl ⟨E, ⟨hE, Q, hQ, h, hS⟩, rfl⟩)
    · exact Or.inr (Or.inr ⟨E, ⟨hE, Q, hQ, h, hS⟩, rfl⟩)
  have hfin : (A ∪ (B ∪ C)).Finite :=
    (classesWith_finite _ _).union ((classesWith_finite _ _).union (classesWith_finite _ _))
  have hA : A.ncard ≤ 508032 :=
    (gWith_extensionOfKernelOrder_by_restricted_quotient_le HasNormalSylowTwo 3 144 224
      (fun Q hQ _ => order_three_extensions_of_one_hundred_forty_four_le Q hQ)).trans
      (Nat.mul_le_mul_right 224 normal_sylow_two_one_hundred_forty_four_classes_le)
  have hB : B.ncard ≤ 677376 :=
    (gWith_extensionOfKernelOrder_by_restricted_quotient_le HasNormalThree 3 144 224
      (fun Q hQ _ => order_three_extensions_of_one_hundred_forty_four_le Q hQ)).trans
      (Nat.mul_le_mul_right 224 normal_three_one_hundred_forty_four_classes_le)
  have hNormalNine (Q : FiniteGrp.{0}) (hQ : Nat.card Q = 144) (h : Nine Q) :
      gWith (ExtensionOfKernelOrder 3 Q) 432 ≤ 43 := by
    obtain ⟨P, hn, hP⟩ := h
    let : P.Normal := hn
    exact order_three_extensions_of_normal_nine_quotient_le Q hQ P hP
  have hC : C.ncard ≤ 516000 :=
    (gWith_extensionOfKernelOrder_by_restricted_quotient_le Nine 3 144 43 hNormalNine).trans
      (Nat.mul_le_mul_right 43 gWith_normal_nine_one_hundred_forty_four_le)
  calc
    _ ≤ (A ∪ (B ∪ C)).ncard := Set.ncard_le_ncard hcover hfin
    _ ≤ A.ncard + (B ∪ C).ncard := Set.ncard_union_le _ _
    _ ≤ A.ncard + (B.ncard + C.ncard) := Nat.add_le_add_left (Set.ncard_union_le _ _) _
    _ ≤ 1701408 := Nat.add_le_add hA (Nat.add_le_add hB hC)

/--
info: 'Erdos1160.normal_three_four_hundred_thirty_two_classes_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms normal_three_four_hundred_thirty_two_classes_le

end Erdos1160
