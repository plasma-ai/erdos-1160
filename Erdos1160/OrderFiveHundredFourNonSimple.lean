module

public import Erdos1160.Classes
public import Erdos1160.OrderFiveHundredFourSimple
import Erdos1160.OrderFiveHundredFourNormalThree
import Erdos1160.OrderFiveHundredFourNormalNine
import Erdos1160.OrderSeventyTwo

/-!
# The nonsimple groups of order five hundred four

The Sylow seven count puts every nonsimple group in one of three
normal-subgroup families, with subgroup orders seven, three, or nine.
-/

@[expose] public section

namespace Erdos1160

/-- At most 562840 classes at order 504 are nonsimple. -/
theorem gWith_nonsimple_order_five_hundred_four_le :
    gWith (fun G : FiniteGrp.{0} => ¬ IsSimpleGroup G) 504 ≤ 562840 := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let A := classesWith (HasNormalPrime 7) 504
  let B := classesWith HasNormalThree 504
  let C := classesWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 9) 504
  have hcover : classesWith (fun G : FiniteGrp.{0} => ¬ IsSimpleGroup G) 504 ⊆ A ∪ (B ∪ C) := by
    rintro _ ⟨G, ⟨hG, hGsimple⟩, rfl⟩
    rcases card_sylow_seven_order_five_hundred_four_cases hG with hs | hs | hs
    · exact Or.inl ⟨G, ⟨hG, exists_normal_seven_of_order_five_hundred_four_of_card_sylow_eq_one hG hs⟩, rfl⟩
    · obtain ⟨N, hN, hn | hn⟩ := exists_normal_order_three_or_nine_of_card_sylow_seven_eq_eight hG hs
      · exact Or.inr (Or.inl ⟨G, ⟨hG, N, hN, hn⟩, rfl⟩)
      · exact Or.inr (Or.inr ⟨G, ⟨hG, N, hN, hn⟩, rfl⟩)
    · exact (hGsimple (isSimpleGroup_of_card_sylow_seven_eq_thirty_six_order_five_hundred_four hG hs)).elim
  have hA : A.ncard ≤ 20952 :=
    (normal_prime_classes_le 7 72 (by decide)).trans
      (Nat.mul_le_mul_left 72 g_seventy_two_le_two_hundred_ninety_one)
  have hB : B.ncard ≤ 132288 := normal_three_five_hundred_four_classes_le
  have hC : C.ncard ≤ 409600 := gWith_normal_nine_order_five_hundred_four_le
  have hfin : (A ∪ (B ∪ C)).Finite :=
    (classesWith_finite _ _).union ((classesWith_finite _ _).union (classesWith_finite _ _))
  calc
    _ ≤ (A ∪ (B ∪ C)).ncard := Set.ncard_le_ncard hcover hfin
    _ ≤ A.ncard + (B.ncard + C.ncard) :=
      (Set.ncard_union_le _ _).trans (Nat.add_le_add_left (Set.ncard_union_le _ _) _)
    _ ≤ 562840 := by omega

/-- A bound for the simple classes suffices for the full order-504 estimate. -/
theorem g_five_hundred_four_le_of_simple_classes_le
    (h : gWith (fun G : FiniteGrp.{0} => IsSimpleGroup G) 504 ≤ 5153591) : g 504 ≤ 5716431 := by
  let A := classesWith (fun G : FiniteGrp.{0} => IsSimpleGroup G) 504
  let B := classesWith (fun G : FiniteGrp.{0} => ¬ IsSimpleGroup G) 504
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 504} ⊆ A ∪ B := by
    rintro _ ⟨G, hG, rfl⟩
    by_cases hs : IsSimpleGroup G
    · exact Or.inl ⟨G, ⟨hG, hs⟩, rfl⟩
    · exact Or.inr ⟨G, ⟨hG, hs⟩, rfl⟩
  calc
    g 504 ≤ (A ∪ B).ncard :=
      Set.ncard_le_ncard hcover ((classesWith_finite _ _).union (classesWith_finite _ _))
    _ ≤ A.ncard + B.ncard := Set.ncard_union_le _ _
    _ ≤ 5153591 + 562840 := Nat.add_le_add h gWith_nonsimple_order_five_hundred_four_le
    _ = 5716431 := rfl

end Erdos1160

/-- info: 'Erdos1160.gWith_nonsimple_order_five_hundred_four_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_nonsimple_order_five_hundred_four_le

/-- info: 'Erdos1160.g_five_hundred_four_le_of_simple_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_five_hundred_four_le_of_simple_classes_le
