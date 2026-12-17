module

public import Erdos1160.OrderFiveHundredFourDegreeNine
public import Erdos1160.OrderFiveHundredFourNonSimple
public import Erdos1160.OrderFiveHundredFourSimpleSylow
public import Erdos1160.OrderFiveHundredFourSimpleTwo

/-!
# Groups of order five hundred four

The faithful action on nine Sylow two subgroups bounds the simple groups.
The remaining groups have a normal subgroup of order seven, three, or nine.
-/

@[expose] public section

namespace Erdos1160

/-- The faithful nine-point action bounds the simple classes at order 504. -/
theorem order_five_hundred_four_simple_classes_le :
    gWith (fun G : FiniteGrp.{0} => IsSimpleGroup G) 504 ≤ 2177280 := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have hcov : classesWith (fun G : FiniteGrp.{0} => IsSimpleGroup G) 504 ⊆
      classesWith HasThirtySixSylowSevenDegreeNine 504 := by
    rintro _ ⟨G, ⟨hG, hS⟩, rfl⟩
    let : IsSimpleGroup G := hS
    have hs := has_thirty_six_sylow_seven_degree_nine_of_simple G (order_five_hundred_four_simple_card_sylow_two hG)
      (order_five_hundred_four_simple_card_sylow_seven hG)
    exact ⟨G, ⟨hG, hs⟩, rfl⟩
  exact (Set.ncard_le_ncard hcov (classesWith_finite _ _)).trans order_five_hundred_four_degree_nine_classes_le

/-- The simple and nonsimple counts give the required order-504 estimate. -/
theorem g_five_hundred_four_le : g 504 ≤ 5716431 :=
  g_five_hundred_four_le_of_simple_classes_le (order_five_hundred_four_simple_classes_le.trans (by decide))

end Erdos1160

/-- info: 'Erdos1160.g_five_hundred_four_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_five_hundred_four_le
